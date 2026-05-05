import * as PIXI from 'pixi.js';

// ─── Internal state ────────────────────────────────────────────────────────────

let app = null;
let graphContainer = null;  // world container (panned/zoomed)
let edgeLayer = null;       // edges drawn below nodes
let nodeLayer = null;       // nodes drawn above edges
let edgeGfx   = null;       // Task 2: single shared Graphics for all edges

// Task 1: Map-based node store + adjacency index
let nodeById  = new Map();  // Map<id, node>
let nodeEdges = new Map();  // Map<id, edge[]> — O(1) lookup per node
let edges     = [];         // [{ source, target, directed, weight, color }]

let isDragging = false;
let dragNode = null;
let dragStartLocal = { x: 0, y: 0 };

let isPanning = false;
let panLastPos = { x: 0, y: 0 };

// Task 3: Dirty flags + throttle constants
let _vpDirty      = false;
let _edgeDirty    = false;
let _lastEdgeDraw = 0;
let _lastVPDraw   = 0;
const VP_THROTTLE_MS   = 50;  // max 20 VP updates/s
// Task E: per-LOD edge throttle — heavier LODs redraw less frequently
const EDGE_THROTTLE = { 0: 50, 1: 16, 2: 33 }; // LOD0≈20fps (just clears), LOD1=60fps, LOD2≈30fps

// Task 4: Spatial Hash Grid
class SpatialGrid {
    constructor(cellSize = 200) {
        this.cellSize  = cellSize;
        this._cells    = new Map(); // Map<hash, Set<id>>
        this._nodeCell = new Map(); // Map<id, {cx,cy}>
    }
    _hash(cx, cy) { return (cx << 16) ^ cy; }
    _cell(x, y)   { return { cx: Math.floor(x / this.cellSize), cy: Math.floor(y / this.cellSize) }; }

    insert(id, x, y) {
        const { cx, cy } = this._cell(x, y);
        const h = this._hash(cx, cy);
        if (!this._cells.has(h)) this._cells.set(h, new Set());
        this._cells.get(h).add(id);
        this._nodeCell.set(id, { cx, cy });
    }
    remove(id) {
        const cell = this._nodeCell.get(id);
        if (!cell) return;
        this._cells.get(this._hash(cell.cx, cell.cy))?.delete(id);
        this._nodeCell.delete(id);
    }
    move(id, x, y) {
        const { cx, cy } = this._cell(x, y);
        const prev = this._nodeCell.get(id);
        if (prev && prev.cx === cx && prev.cy === cy) return;
        this.remove(id);
        this.insert(id, x, y);
    }
    query(l, t, r, b) {
        const result = new Set();
        const cxMin = Math.floor(l / this.cellSize);
        const cyMin = Math.floor(t / this.cellSize);
        const cxMax = Math.floor(r / this.cellSize);
        const cyMax = Math.floor(b / this.cellSize);
        for (let cx = cxMin; cx <= cxMax; cx++) {
            for (let cy = cyMin; cy <= cyMax; cy++) {
                const set = this._cells.get(this._hash(cx, cy));
                if (set) for (const id of set) result.add(id);
            }
        }
        return result;
    }
    clear() { this._cells.clear(); this._nodeCell.clear(); }
}

const grid        = new SpatialGrid(200);
const VP_MARGIN   = 150; // world-space px added around viewport for query
let _visibleIds   = new Set();

// Task 6: Texture cache for node sprites
const _texCache = new Map(); // Map<string, PIXI.Texture>

// Task 7: Sprite pool — avoids GC churn on clearGraph / loadGraph
const _spritePool = [];

// Task G: ParticleContainer dot mode — zero per-node CPU overhead at extreme zoom-out
let _particleContainer = null;          // created in init()
const _dotPool         = [];            // pool of cheap dot sprites
const _activeDots      = new Map();     // Map<id, Sprite> currently in _particleContainer
let   _renderMode      = 'sprite';      // 'sprite' | 'dot'

// Viewport virtualization: tracks which node ids are currently in nodeLayer
let _inContainerIds = new Set();

// Task C: edges with at least one endpoint in the current visible set (rebuilt on VP update)
let _visibleEdges = [];

// Hover-edge mode — when enabled, only edges of the hovered node are drawn
let _hoverEdgeMode = false;
let _hoveredNodeId  = null;

// Task B: VP bounds in world-space for edge culling — no margin, updated once per redraw
const _vpBoundsExact = { l: 0, t: 0, r: 0, b: 0 };

// Task 9: LOD thresholds + per-LOD draw caps
let LOD_NO_EDGE_SCALE = 0.02;
let LOD_SIMPLE_SCALE  = 0.10;
let LOD_NO_EDGE_COUNT = 5000;
let LOD_SIMPLE_COUNT  = 1000;
let MAX_EDGE_DRAWS    = { 1: 10000, 2: 8000 };

// Node quality LOD — hides labels / swaps to dot texture when zoomed out
let LOD_NODE_LABEL_SCALE  = 0.20; // hide labels below this zoom
let LOD_NODE_SIMPLE_SCALE = 0.05; // use dot texture below this zoom
let _currentNodeQuality   = 2;    // 2=full, 1=no-label, 0=dot
let _currentTexResolution = 1.0;   // texture pixel density: 1.0, 0.5, or 0.25
let _simpleDotTex          = null; // generated in init()

// Quality presets — 4 = ultra (default), 3 = high, 2 = medium, 1 = low
// nodeLabelScale  : labels hidden below this zoom (lower = degrade only at extreme zoom-out)
// nodeSimpleScale : switch to dot sprites below this zoom (lower = keep full sprites longer)
const QUALITY_PRESETS = {
    1: { noEdgeScale: 0.10, simpleScale: 0.35, noEdgeCount:  500, simpleCount:  100, capLOD1: 1500, capLOD2:  800, nodeLabelScale: 0.30, nodeSimpleScale: 0.06 },
    2: { noEdgeScale: 0.07, simpleScale: 0.25, noEdgeCount: 1200, simpleCount:  250, capLOD1: 3000, capLOD2: 1500, nodeLabelScale: 0.18, nodeSimpleScale: 0.04 },
    3: { noEdgeScale: 0.05, simpleScale: 0.18, noEdgeCount: 2000, simpleCount:  400, capLOD1: 5000, capLOD2: 2500, nodeLabelScale: 0.10, nodeSimpleScale: 0.02 },
    4: { noEdgeScale: 0.02, simpleScale: 0.10, noEdgeCount: 5000, simpleCount: 1000, capLOD1:10000, capLOD2: 8000, nodeLabelScale: 0.06, nodeSimpleScale: 0.01 },
};

const NODE_RADIUS = 20;
let NODE_COLOR        = 0x0000ff;
let NODE_BORDER_COLOR = null;   // null = sem borda
let NODE_BORDER_WIDTH = 2;
let EDGE_COLOR        = 0x000000;
const LABEL_STYLE = new PIXI.TextStyle({ fontSize: 13, fill: 0x000000, fontFamily: 'sans-serif' });

// ─── Init ──────────────────────────────────────────────────────────────────────

/**
 * Initialise the Pixi application and attach it to `containerEl`.
 * @param {HTMLElement} containerEl
 * @param {{ width?: number, height?: number, quality?: 1|2|3|4 }} [options]
 *   quality — LOD quality preset: 4 = ultra (default), 3 = high, 2 = medium, 1 = low
 * @returns {Promise<PIXI.Application>}
 */
async function init(containerEl, options = {}) {
    setLODConfig(QUALITY_PRESETS[options.quality ?? 4]);
    if (options.hoverEdgeMode != null) _hoverEdgeMode = options.hoverEdgeMode;
    // Apply fallback styles so the container is visible without any CSS from the user.
    const cs = getComputedStyle(containerEl);
    if (cs.display === 'inline') containerEl.style.display = 'block';
    if (!containerEl.style.width  && containerEl.clientWidth  === 0) containerEl.style.width  = '100%';
    if (!containerEl.style.height && containerEl.clientHeight === 0) containerEl.style.height = '600px';

    // Force reflow so dimensions are committed before Pixi reads them.
    void containerEl.getBoundingClientRect();

    app = new PIXI.Application();
    await app.init({
        background:      options.background     ?? 0xffffff,
        antialias:       options.antialias       ?? true,
        resolution:      options.resolution      ?? (devicePixelRatio ?? 1),
        autoDensity:     true,
        powerPreference: options.powerPreference ?? 'high-performance',
        resizeTo:        containerEl,
    });

    containerEl.appendChild(app.canvas);

    app.canvas.style.display = 'block';
    app.canvas.style.width   = '100%';
    app.canvas.style.height  = '100%';

    graphContainer = new PIXI.Container();
    app.stage.addChild(graphContainer);

    edgeLayer = new PIXI.Container();
    nodeLayer = new PIXI.Container();
    graphContainer.addChild(edgeLayer);
    graphContainer.addChild(nodeLayer);

    // Task 2: single shared Graphics for all edges
    edgeGfx = new PIXI.Graphics();
    edgeLayer.addChild(edgeGfx);

    // Task G: ParticleContainer for ultra zoom-out dot mode (200k+ sprites, no per-node overhead)
    _particleContainer = new PIXI.ParticleContainer(200000, {
        position: true, alpha: true, scale: true, tint: true,
        rotation: false, uvs: false,
    });
    graphContainer.addChild(_particleContainer);
    _particleContainer.visible = false;

    // Node quality LOD: a tiny dot texture (white, tinted per node at runtime)
    const dotG = new PIXI.Graphics();
    const DOT_R = 5;
    dotG.circle(DOT_R, DOT_R, DOT_R);
    dotG.fill({ color: 0xffffff });
    _simpleDotTex = app.renderer.generateTexture(dotG);

    // Task 3: ticker-driven update loop with throttling
    app.ticker.add(() => {
        const now = performance.now();
        if (_vpDirty && (now - _lastVPDraw) >= VP_THROTTLE_MS) {
            _updateViewport();
            _lastVPDraw = now;
            _vpDirty = false;
        }
        if (_edgeDirty) {
            const throttle = EDGE_THROTTLE[_getLOD()]; // Task E: per-LOD throttle
            if ((now - _lastEdgeDraw) >= throttle) {
                _redrawAllEdges();
                _lastEdgeDraw = now;
                _edgeDirty = false;
            }
        }
    });

    _attachEvents();

    return app;
}

// ─── Task 3: Dirty flag helpers ────────────────────────────────────────────────

/** Mark only the viewport as dirty (triggers culling update). */
function markVPDirty()   { _vpDirty   = true; }
/** Mark edges as dirty (triggers full edge redraw on next tick). */
function markEdgeDirty() { _edgeDirty = true; }
/** Mark both viewport and edges as dirty. */
function markDirty()     { _vpDirty   = true; _edgeDirty = true; }

// ─── Graph data ────────────────────────────────────────────────────────────────

/**
 * Add a node at (x, y) with an optional label.
 * @param {{ id?: string|number, x: number, y: number, label?: string }} opts
 * @returns {{ id, x, y, label }}
 */
function addNode({ id, x, y, label = '', color, labelColor, borderColor }) {
    const nodeId      = id ?? nodeById.size;
    const nodeColor   = color        ?? NODE_COLOR;
    const nodeBorder  = borderColor  !== undefined ? borderColor : NODE_BORDER_COLOR;

    // Task 6: use a cached texture instead of a live Graphics
    // Task 7: acquire from sprite pool instead of always constructing
    const tex = _getNodeTex(NODE_RADIUS, nodeColor, nodeBorder, NODE_BORDER_WIDTH);
    const gfx = _acquireSprite(tex, _spritePool);
    gfx.anchor.set(0.5, 0.5);
    gfx.x = x;
    gfx.y = y;
    gfx.eventMode = 'static';
    gfx.cursor = 'pointer';

    const labelStyle  = labelColor != null
        ? new PIXI.TextStyle({ fontSize: 13, fill: labelColor, fontFamily: 'sans-serif' })
        : LABEL_STYLE;
    const labelText = new PIXI.Text({ text: label, style: labelStyle });
    labelText.anchor.set(0.5, 0);
    labelText.x = 0;
    labelText.y = NODE_RADIUS + 4;
    labelText.eventMode = 'none';

    gfx.addChild(labelText);
    // Note: NOT added to nodeLayer here — _updateViewport manages that

    const node = { id: nodeId, x, y, gfx, tex, label, labelText, color: nodeColor, borderColor: nodeBorder };
    gfx.on('pointerdown', (e) => _onNodePointerDown(e, node));
    gfx.on('pointerover', () => {
        if (!_hoverEdgeMode || isDragging) return;
        _hoveredNodeId = nodeId;
        markEdgeDirty();
    });
    gfx.on('pointerout', () => {
        if (!_hoverEdgeMode || isDragging) return;
        if (_hoveredNodeId === nodeId) { _hoveredNodeId = null; markEdgeDirty(); }
    });

    // Task 1: store in Map + initialise adjacency list
    nodeById.set(nodeId, node);
    nodeEdges.set(nodeId, []);

    // Task 4: insert into spatial grid
    grid.insert(nodeId, x, y);

    // Task 5: trigger viewport check so new node visibility is evaluated
    markVPDirty();

    return { id: nodeId, x, y, label };
}

/**
 * Add an edge between two node ids.
 * @param {{ source: string|number, target: string|number, directed?: boolean, weight?: number }} opts
 */
function addEdge({ source, target, directed = false, weight = 1, color }) {
    // Task 2: no per-edge Graphics object
    const edge = { source, target, directed, weight, color: color ?? null };
    edges.push(edge);

    // Task 1: maintain adjacency index on both endpoints
    nodeEdges.get(source)?.push(edge);
    if (target !== source) nodeEdges.get(target)?.push(edge);

    // Task C: track immediately if at least one endpoint is currently visible
    if (_visibleIds.has(source) || _visibleIds.has(target)) {
        _visibleEdges.push(edge);
    }

    // Task 3: schedule redraw via dirty flag
    markEdgeDirty();
    return { source, target, directed, weight };
}

/**
 * Load a graph from a plain object `{ nodes, edges, arcs }`.
 * Mirrors the format used by `writeJson` / `parseSVG` in the original script.
 * @param {{ nodes: Array, edges: Array, arcs?: Array }} data
 * @param {{ width?: number, height?: number }} [bounds]  — used to de-normalise Pajek coords
 * @param {{ onProgress?: (loaded: number, total: number) => void }} [opts]
 */
async function loadGraph(data, bounds = {}, { onProgress } = {}) {
    clearGraph();
    const W = bounds.width  ?? (app?.screen.width  ?? 1500);
    const H = bounds.height ?? (app?.screen.height ?? 700);

    // Task F: insert nodes in chunks, yielding to rAF between each to avoid blocking the UI.
    const nodeList = data.nodes ?? [];
    const CHUNK = 500;
    for (let i = 0; i < nodeList.length; i += CHUNK) {
        const end = Math.min(i + CHUNK, nodeList.length);
        for (let k = i; k < end; k++) {
            const n = nodeList[k];
            const x = n.x != null ? (n.x <= 1 ? n.x * W : n.x) : Math.random() * W;
            const y = n.y != null ? (n.y <= 1 ? n.y * H : n.y) : Math.random() * H;
            addNode({ id: n.id ?? n.index ?? k, x, y, label: n.label ?? String(k) });
        }
        onProgress?.(end, nodeList.length);
        if (end < nodeList.length) await new Promise(r => requestAnimationFrame(r));
    }

    (data.edges ?? []).forEach(e => addEdge({ source: e.source, target: e.target, directed: false, weight: e.weight ?? 1, color: e.color }));
    (data.arcs  ?? []).forEach(a => addEdge({ source: a.source, target: a.target, directed: true,  weight: a.weight ?? 1, color: a.color }));
}

/**
 * Remove all nodes and edges from the canvas.
 */
function clearGraph() {
    for (const id of _inContainerIds) {
        const node = nodeById.get(id);
        if (node) {
            nodeLayer.removeChild(node.gfx);
            _releaseSprite(node.gfx, _spritePool);
        }
    }
    // Release sprites for nodes that were never added to the container
    for (const node of nodeById.values()) {
        if (!_inContainerIds.has(node.id)) {
            _releaseSprite(node.gfx, _spritePool);
        }
    }
    edgeGfx?.clear();
    // Task G: flush ParticleContainer dot mode before clearing data
    if (_particleContainer) {
        for (const id of [..._activeDots.keys()]) _releaseDot(id);
    }
    _renderMode = 'sprite';
    if (nodeLayer) nodeLayer.visible = true;
    if (_particleContainer) _particleContainer.visible = false;
    nodeById.clear();
    nodeEdges.clear();
    edges = [];
    _visibleEdges = [];       // Task C
    grid.clear();
    _visibleIds.clear();
    _inContainerIds.clear();
}

// ─── Random graph ──────────────────────────────────────────────────────────────

/**
 * Generate and render a random graph.
 * @param {number} nodeCount   — number of nodes
 * @param {number} edgeCount   — number of random edges
 * @param {{ width?: number, height?: number, directed?: boolean, onProgress?: Function }} [opts]
 * @returns {Promise<{ nodes: Array, edges: Array }>}
 */
async function createRandomGraph(nodeCount, edgeCount, opts = {}) {
    // Scale the world proportionally to node count so nodes aren't cramped.
    // ~80px² per node keeps comfortable spacing; screen size is the minimum.
    const baseW    = app?.screen.width  ?? 1500;
    const baseH    = app?.screen.height ?? 700;
    const area     = Math.max(baseW * baseH, nodeCount * 6400); // 80² px per node
    const ratio    = baseW / baseH;
    const scaledW  = Math.sqrt(area * ratio);
    const scaledH  = Math.sqrt(area / ratio);
    const W        = opts.width    ?? scaledW;
    const H        = opts.height   ?? scaledH;
    const directed = opts.directed ?? false;
    const onProgress = opts.onProgress ?? null;

    clearGraph();

    // Task F: insert nodes in chunks, yielding to rAF between each to avoid blocking the UI.
    const CHUNK   = 500;
    const padding = NODE_RADIUS * 2;
    for (let i = 0; i < nodeCount; i += CHUNK) {
        const end = Math.min(i + CHUNK, nodeCount);
        for (let j = i; j < end; j++) {
            addNode({
                id:    j,
                x:     padding + Math.random() * (W - padding * 2),
                y:     padding + Math.random() * (H - padding * 2),
                label: String(j),
            });
        }
        onProgress?.(end, nodeCount);
        if (end < nodeCount) await new Promise(r => requestAnimationFrame(r));
    }

    for (let i = 0; i < edgeCount; i++) {
        const s = Math.floor(Math.random() * nodeCount);
        let   t = Math.floor(Math.random() * nodeCount);
        if (t === s) t = (s + 1) % nodeCount;
        addEdge({ source: s, target: t, directed });
    }

    return { nodes: [...nodeById.values()].map(n => ({ id: n.id, x: n.x, y: n.y, label: n.label })), edges };
}

// ─── Export ────────────────────────────────────────────────────────────────────

/**
 * Serialise the current graph to the Pajek .net format and trigger download.
 */
function exportPajek() {
    const W = app?.screen.width  ?? 1500;
    const H = app?.screen.height ?? 700;

    const dirEdges = edges.filter(e => !e.directed);
    const arcs     = edges.filter(e =>  e.directed);

    let content = `*Vertices ${nodeById.size}\n`;
    for (const n of nodeById.values()) {
        content += `${n.id} "${n.label}" ${(n.x / W).toFixed(4)} ${(n.y / H).toFixed(4)}\n`;
    }

    if (dirEdges.length) {
        content += `*Edges\n`;
        dirEdges.forEach(e => { content += `${e.source} ${e.target} 1\n`; });
    }
    if (arcs.length) {
        content += `*Arcs\n`;
        arcs.forEach(e => { content += `${e.source} ${e.target} 1\n`; });
    }

    _downloadText(content, 'data.net', 'text/plain');
}

/**
 * Serialise the current graph to JSON and trigger download.
 */
function exportJson() {
    const data = {
        nodes: [...nodeById.values()].map(n => ({ id: n.id, label: n.label })),
        edges: edges.filter(e => !e.directed).map(e => ({ source: e.source, target: e.target })),
        arcs:  edges.filter(e =>  e.directed).map(e => ({ source: e.source, target: e.target })),
    };
    _downloadText(JSON.stringify(data, null, 2), 'data.json', 'application/json');
}

// ─── Camera ────────────────────────────────────────────────────────────────────

/** Reset pan and zoom to the original view. */
function resetCamera() {
    graphContainer.x = 0;
    graphContainer.y = 0;
    graphContainer.scale.set(1);
}

// ─── Internal helpers ──────────────────────────────────────────────────────────

// Task 6: Return a cached texture for a node of given appearance.
// resolution controls pixel density: 1.0 = full, 0.5 = half (4× fewer pixels), 0.25 = quarter (16× fewer).
function _getNodeTex(radius, color, borderColor, borderWidth, resolution = 1.0) {
    const key = `${radius}_${color}_${borderColor}_${borderWidth}_${resolution}`;
    if (_texCache.has(key)) return _texCache.get(key);

    // Draw onto a temp Graphics centered at (radius+pad, radius+pad)
    // so the texture top-left starts at (0,0).
    const pad = borderColor != null ? Math.ceil(borderWidth / 2) : 0;
    const g = new PIXI.Graphics();
    g.circle(radius + pad, radius + pad, radius);
    g.fill({ color });
    if (borderColor != null) {
        g.stroke({ width: borderWidth, color: borderColor });
    }

    const tex = app.renderer.generateTexture(g, { resolution });
    _texCache.set(key, tex);
    return tex;
}

// Task 5: Compute the current viewport bounds in world-space.
function _getViewportBounds() {
    const s  = graphContainer.scale.x;
    const ox = graphContainer.x;
    const oy = graphContainer.y;
    const w  = app.screen.width;
    const h  = app.screen.height;
    return {
        l: -ox / s              - VP_MARGIN,
        t: -oy / s              - VP_MARGIN,
        r: (-ox + w) / s        + VP_MARGIN,
        b: (-oy + h) / s        + VP_MARGIN,
    };
}

// Task 5 + G: Add/remove sprites from active layer based on viewport.
// In dot mode (extreme zoom-out), uses ParticleContainer for zero per-node overhead.
function _updateViewport() {
    const { l, t, r, b } = _getViewportBounds();
    const inView  = grid.query(l, t, r, b);
    const newMode = _getNodeQuality() === 0 ? 'dot' : 'sprite'; // Task G

    // Task G: handle render mode transition
    if (newMode !== _renderMode) {
        if (_renderMode === 'sprite') {
            // Flush nodeLayer sprites — keep them attached to their nodes, just remove from stage
            for (const id of [..._inContainerIds]) {
                const node = nodeById.get(id);
                if (node) nodeLayer.removeChild(node.gfx);
            }
            _inContainerIds.clear();
            nodeLayer.visible = false;
            _particleContainer.visible = true;
        } else {
            // Flush ParticleContainer dots back to pool
            for (const id of [..._activeDots.keys()]) _releaseDot(id);
            _particleContainer.visible = false;
            nodeLayer.visible = true;
        }
        _renderMode = newMode;
    }

    if (_renderMode === 'dot') {
        // Manage dots in ParticleContainer — no pointer events, minimal per-node cost
        for (const id of _visibleIds) {
            if (!inView.has(id)) _releaseDot(id);
        }
        for (const id of inView) {
            if (!_activeDots.has(id)) {
                const node = nodeById.get(id);
                if (!node) continue;
                const sp = _acquireDot();
                sp.position.set(node.x, node.y);
                sp.tint = node.color ?? NODE_COLOR;
                _particleContainer.addChild(sp);
                _activeDots.set(id, sp);
            }
        }
    } else {
        // Sprite mode: manage nodeLayer membership
        for (const id of _inContainerIds) {
            if (!inView.has(id)) {
                const node = nodeById.get(id);
                if (node) nodeLayer.removeChild(node.gfx);
                _inContainerIds.delete(id);
            }
        }
        for (const id of inView) {
            if (!_inContainerIds.has(id)) {
                const node = nodeById.get(id);
                if (node) {
                    _setNodeQuality(node, _currentNodeQuality);
                    nodeLayer.addChild(node.gfx);
                    _inContainerIds.add(id);
                }
            }
        }
    }

    _visibleIds = inView;
    _rebuildVisibleEdges(); // Task C: refresh edge index for the new visible set
    markEdgeDirty();
    _applyNodeLOD(); // update node visual quality for the new zoom level
}

// Returns desired node quality: 2=full (sprite+label), 1=sprite no-label, 0=dot
function _getNodeQuality() {
    const scale = graphContainer?.scale.x ?? 1;
    if (scale < LOD_NODE_SIMPLE_SCALE) return 0; // Task D: activate dot texture mode
    if (scale < LOD_NODE_LABEL_SCALE)  return 1;
    return 2;
}

// Returns the texture resolution tier for the current zoom level.
// Apparent on-screen diameter = NODE_RADIUS * 2 * scale.
// Below 20px screen diameter there is no visible difference vs a lower-res texture.
function _getTexResolution() {
    const apparent = NODE_RADIUS * 2 * (graphContainer?.scale.x ?? 1);
    if (apparent >= 20) return 1.0;   // full res — node ≥ 20px on screen
    if (apparent >= 8)  return 0.5;   // half res — 4× fewer pixels, node 8–20px
    return 0.25;                      // quarter res — 16× fewer pixels, node < 8px
}

// Apply node visual quality to all currently visible (in-container) nodes.
function _applyNodeLOD() {
    const q = _getNodeQuality();
    const r = _getTexResolution();
    if (q === _currentNodeQuality && r === _currentTexResolution) return;
    _currentNodeQuality   = q;
    _currentTexResolution = r;

    for (const id of _inContainerIds) {
        const node = nodeById.get(id);
        if (!node) continue;
        _setNodeQuality(node, q, r);
    }
}

// Apply quality level to a single node sprite.
function _setNodeQuality(node, q, resolution = _currentTexResolution) {
    if (q === 0) {
        // Tiny dot — swap texture and tint to the node's color
        node.gfx.texture = _simpleDotTex;
        node.gfx.tint    = node.color ?? NODE_COLOR;
        node.labelText.visible = false;
    } else if (q === 1) {
        // Full-size sprite at reduced resolution, no label
        node.gfx.texture = _getNodeTex(NODE_RADIUS, node.color ?? NODE_COLOR, node.borderColor ?? null, NODE_BORDER_WIDTH, resolution);
        node.gfx.tint    = 0xffffff;
        node.labelText.visible = false;
    } else {
        // Full quality at appropriate resolution
        node.gfx.texture = _getNodeTex(NODE_RADIUS, node.color ?? NODE_COLOR, node.borderColor ?? null, NODE_BORDER_WIDTH, resolution);
        node.gfx.tint    = 0xffffff;
        node.labelText.visible = true;
    }
}

// Task 9: determine edge Level-of-Detail from current scale + visible node count.
function _getLOD() {
    const scale = graphContainer?.scale.x ?? 1;
    const count = _visibleIds.size;
    if (scale < LOD_NO_EDGE_SCALE || count > LOD_NO_EDGE_COUNT) return 0;
    if (scale < LOD_SIMPLE_SCALE  || count > LOD_SIMPLE_COUNT)  return 1;
    return 2;
}

// Task A + B + C + 9 + 10: batched redraw — 1 stroke call per distinct style group.
function _redrawAllEdges() {
    edgeGfx.clear();

    // Hover-edge mode: draw only edges connected to the hovered node (full quality, no cap)
    if (_hoverEdgeMode) {
        if (_hoveredNodeId == null) return;
        _updateVPBoundsExact();
        const hoverEdges = nodeEdges.get(_hoveredNodeId) ?? [];
        const byStyle = new Map();
        for (const edge of hoverEdges) {
            const src = nodeById.get(edge.source);
            const tgt = nodeById.get(edge.target);
            if (!src || !tgt) continue;
            const lw    = 1.5 * (edge.weight ?? 1);
            const color = edge.color ?? EDGE_COLOR;
            const key   = `${color}_${lw}`;
            if (!byStyle.has(key)) byStyle.set(key, { color, lw, lines: [], arrows: [] });
            const bucket = byStyle.get(key);
            bucket.lines.push({ sx: src.x, sy: src.y, tx: tgt.x, ty: tgt.y });
            if (edge.directed) bucket.arrows.push({ src, tgt });
        }
        for (const { color, lw, lines } of byStyle.values()) {
            for (const { sx, sy, tx, ty } of lines) { edgeGfx.moveTo(sx, sy); edgeGfx.lineTo(tx, ty); }
            edgeGfx.stroke({ width: lw, color });
        }
        for (const { color, lw, arrows } of byStyle.values()) {
            if (!arrows.length) continue;
            for (const { src, tgt } of arrows) _addArrowPath(edgeGfx, src, tgt);
            edgeGfx.stroke({ width: lw, color });
        }
        return;
    }

    const lod = _getLOD();
    if (lod === 0) return;

    // Task B: update VP bounds once for this entire frame
    _updateVPBoundsExact();

    const cap = MAX_EDGE_DRAWS[lod];

    // Task C: for large graphs use the filtered visible-edge index to avoid iterating
    // hundreds-of-thousands of edges. For smaller graphs use the full list — it's fast
    // enough and avoids the "cross-only" bug where both endpoints are off-screen yet
    // the edge visually crosses the viewport.
    const edgeSrc = edges.length > 40000 ? _visibleEdges : edges;

    if (lod === 1) {
        // LOD 1 — thin semi-transparent lines grouped by color → 1 stroke per color
        const byColor = new Map(); // color → [{sx,sy,tx,ty}]
        let drawn = 0;
        for (const edge of edgeSrc) {         // Task C
            if (drawn >= cap) break;
            const src = nodeById.get(edge.source);
            const tgt = nodeById.get(edge.target);
            if (!src || !tgt) continue;
            if (!_segmentIntersectsVP(src.x, src.y, tgt.x, tgt.y)) continue;
            const color = edge.color ?? EDGE_COLOR;
            if (!byColor.has(color)) byColor.set(color, []);
            byColor.get(color).push({ sx: src.x, sy: src.y, tx: tgt.x, ty: tgt.y });
            drawn++;
        }
        for (const [color, segs] of byColor) {
            for (const { sx, sy, tx, ty } of segs) {
                edgeGfx.moveTo(sx, sy);
                edgeGfx.lineTo(tx, ty);
            }
            edgeGfx.stroke({ width: 1, color, alpha: 0.4 }); // 1 draw call per color
        }
    } else {
        // LOD 2 — full lines + optional arrows, batched by (color, lineWidth)
        // Map key: `${color}_${lw}` → { color, lw, lines: [{sx,sy,tx,ty}], arrows: [{src,tgt}] }
        const byStyle = new Map();
        let drawn = 0;
        for (const edge of edgeSrc) {         // Task C
            if (drawn >= cap) break;
            const src = nodeById.get(edge.source);
            const tgt = nodeById.get(edge.target);
            if (!src || !tgt) continue;
            if (!_segmentIntersectsVP(src.x, src.y, tgt.x, tgt.y)) continue;
            const lw    = 1.5 * (edge.weight ?? 1);
            const color = edge.color ?? EDGE_COLOR;
            const key   = `${color}_${lw}`;
            if (!byStyle.has(key)) byStyle.set(key, { color, lw, lines: [], arrows: [] });
            const bucket = byStyle.get(key);
            bucket.lines.push({ sx: src.x, sy: src.y, tx: tgt.x, ty: tgt.y });
            if (edge.directed) bucket.arrows.push({ src, tgt });
            drawn++;
        }
        // Pass 1: batch all line segments per style — 1 stroke call per style group
        for (const { color, lw, lines } of byStyle.values()) {
            for (const { sx, sy, tx, ty } of lines) {
                edgeGfx.moveTo(sx, sy);
                edgeGfx.lineTo(tx, ty);
            }
            edgeGfx.stroke({ width: lw, color });
        }
        // Pass 2: batch arrow heads per style — 1 stroke call per style group with arrows
        for (const { color, lw, arrows } of byStyle.values()) {
            if (arrows.length === 0) continue;
            for (const { src, tgt } of arrows) {
                _addArrowPath(edgeGfx, src, tgt);
            }
            edgeGfx.stroke({ width: lw, color });
        }
    }
}

// Task A: adds arrow head path only — stroke() is called by the caller after batching
// all arrows of the same style into a single draw call.
function _addArrowPath(gfx, src, tgt) {
    const dx  = tgt.x - src.x;
    const dy  = tgt.y - src.y;
    const len = Math.sqrt(dx * dx + dy * dy) || 1;
    const ux  = dx / len;
    const uy  = dy / len;

    // tip stops at the node circumference
    const tx = tgt.x - ux * NODE_RADIUS;
    const ty = tgt.y - uy * NODE_RADIUS;

    const headLen = 12;
    const angle   = 0.45; // radians

    gfx.moveTo(tx, ty);
    gfx.lineTo(tx - headLen * Math.cos(angle) * ux + headLen * Math.sin(angle) * uy,
               ty - headLen * Math.sin(angle) * ux - headLen * Math.cos(angle) * uy);
    gfx.moveTo(tx, ty);
    gfx.lineTo(tx - headLen * Math.cos(angle) * ux - headLen * Math.sin(angle) * uy,
               ty - headLen * Math.cos(angle) * uy + headLen * Math.sin(angle) * ux);
}

// Task B: update the cached VP bounds (no margin) used by _segmentIntersectsVP.
// Called once at the start of _redrawAllEdges — eliminates per-edge divisions.
function _updateVPBoundsExact() {
    const s  = graphContainer.scale.x;
    const ox = graphContainer.x;
    const oy = graphContainer.y;
    _vpBoundsExact.l = -ox / s;
    _vpBoundsExact.t = -oy / s;
    _vpBoundsExact.r = (-ox + app.screen.width)  / s;
    _vpBoundsExact.b = (-oy + app.screen.height) / s;
}

// Task B + 10: Cohen-Sutherland fast reject using cached bounds — no per-call divisions.
function _segmentIntersectsVP(ax, ay, bx, by) {
    const { l, t, r, b } = _vpBoundsExact;
    const c0 = (ax < l ? 1 : 0) | (ax > r ? 2 : 0) | (ay < t ? 4 : 0) | (ay > b ? 8 : 0);
    const c1 = (bx < l ? 1 : 0) | (bx > r ? 2 : 0) | (by < t ? 4 : 0) | (by > b ? 8 : 0);
    return (c0 & c1) === 0;
}

// Task C: rebuild _visibleEdges from the current visible set.
// Collects all edges that have at least one endpoint on or near the screen.
// Used as a fast-path only for very large graphs (> 40k edges) — see _redrawAllEdges.
function _rebuildVisibleEdges() {
    const seen = new Set();
    _visibleEdges = [];
    for (const id of _visibleIds) {
        for (const edge of (nodeEdges.get(id) ?? [])) {
            if (!seen.has(edge)) {
                seen.add(edge);
                _visibleEdges.push(edge);
            }
        }
    }
}

// Task 8 (removed): dot mode caused visual regressions; proper VP virtualization
// via addChild/removeChild in _updateViewport makes it unnecessary.

// Task 7: Acquire a sprite from the given pool, or create a fresh one.
function _acquireSprite(tex, pool) {
    if (pool.length > 0) {
        const s = pool.pop();
        s.texture = tex;
        s.visible = true;
        s.alpha   = 1;
        s.tint    = 0xffffff;
        return s;
    }
    return new PIXI.Sprite(tex);
}

// Task 7: Return a sprite to the given pool for later reuse.
function _releaseSprite(sprite, pool) {
    sprite.visible = false;
    sprite.eventMode = 'none';
    sprite.removeAllListeners();
    while (sprite.children.length) sprite.removeChildAt(0);
    pool.push(sprite);
}

// Task G: acquire a lightweight dot sprite from the pool for ParticleContainer use.
function _acquireDot() {
    const sp = _dotPool.pop() ?? new PIXI.Sprite(_simpleDotTex);
    sp.texture = _simpleDotTex;
    sp.anchor.set(0.5);
    sp.scale.set(NODE_RADIUS / 5); // match node world-space diameter
    sp.alpha   = 1;
    sp.visible = true;
    return sp;
}

// Task G: return a dot sprite to the pool.
function _releaseDot(id) {
    const sp = _activeDots.get(id);
    if (!sp) return;
    _particleContainer.removeChild(sp);
    _activeDots.delete(id);
    _dotPool.push(sp);
}

function _moveNode(node, x, y) {
    node.x = x;
    node.y = y;
    node.gfx.x = x;
    node.gfx.y = y;

    // Task 4: keep grid in sync
    grid.move(node.id, x, y);

    markEdgeDirty();
    markVPDirty();
}

// ─── Event handling ────────────────────────────────────────────────────────────

function _onNodePointerDown(e, node) {
    e.stopPropagation();
    isDragging    = true;
    dragNode      = node;
    const local   = graphContainer.toLocal(e.global);
    dragStartLocal.x = local.x - node.x;
    dragStartLocal.y = local.y - node.y;
    // Pin hover-edge to the dragged node for the duration of the drag
    if (_hoverEdgeMode) { _hoveredNodeId = node.id; markEdgeDirty(); }
}

function _attachEvents() {
    app.stage.eventMode = 'static';
    app.stage.hitArea   = app.screen;

    // panning — pointer down on stage (not on a node)
    app.stage.on('pointerdown', (e) => {
        if (!isDragging) {
            isPanning = true;
            panLastPos.x = e.global.x;
            panLastPos.y = e.global.y;
        }
    });

    app.stage.on('pointermove', (e) => {
        if (isDragging && dragNode) {
            const local = graphContainer.toLocal(e.global);
            _moveNode(dragNode, local.x - dragStartLocal.x, local.y - dragStartLocal.y);
        } else if (isPanning) {
            graphContainer.x += e.global.x - panLastPos.x;
            graphContainer.y += e.global.y - panLastPos.y;
            panLastPos.x = e.global.x;
            panLastPos.y = e.global.y;
            // Task 5: viewport changed — cull on next tick
            markVPDirty();
        }
    });

    app.stage.on('pointerup',      _stopAll);
    app.stage.on('pointerupoutside', _stopAll);

    // zoom via wheel — continuous factor, anchored on mouse position in world-space
    app.canvas.addEventListener('wheel', (e) => {
        e.preventDefault();
        const rect = app.canvas.getBoundingClientRect();
        const mx   = e.clientX - rect.left;
        const my   = e.clientY - rect.top;

        // Convert mouse to world-space before scaling
        const s    = graphContainer.scale.x;
        const wx   = (mx - graphContainer.x) / s;
        const wy   = (my - graphContainer.y) / s;

        const newScale = Math.max(1e-9, s * (1 - e.deltaY * 0.001));
        graphContainer.scale.set(newScale);

        // Reposition so the world point under the mouse stays fixed
        graphContainer.x = mx - wx * newScale;
        graphContainer.y = my - wy * newScale;

        // Task 5+8: update viewport synchronously on zoom so
        // _visibleIds and nodeLayer membership are always fresh.
        _updateViewport();
        markEdgeDirty();
    }, { passive: false });
}

function _stopAll() {
    const wasDragging = isDragging;
    isDragging = false;
    dragNode   = null;
    isPanning  = false;
    // After drag ends, clear hovered node so edges disappear until next hover
    if (wasDragging && _hoverEdgeMode) { _hoveredNodeId = null; markEdgeDirty(); }
}

function _downloadText(content, filename, mime) {
    const blob = new Blob([content], { type: mime });
    const link = document.createElement('a');
    link.href  = URL.createObjectURL(blob);
    link.download = filename;
    document.body.appendChild(link);
    link.click();
    document.body.removeChild(link);
    URL.revokeObjectURL(link.href);
}

// ─── Style setters ────────────────────────────────────────────────────────────

/** Define a cor padrão dos vértices. @param {number} color — ex: 0xff0000 */
function setNodeColor(color) { NODE_COLOR = color; }

/**
 * Define a cor e espessura da borda dos vértices.
 * Passe `null` em color para remover a borda.
 * @param {number|null} color
 * @param {number} [width=2]
 */
function setNodeBorderColor(color, width = 2) { NODE_BORDER_COLOR = color; NODE_BORDER_WIDTH = width; }

/** Define a cor padrão das arestas. @param {number} color */
function setEdgeColor(color) { EDGE_COLOR = color; }

/** Define a cor padrão dos labels. @param {number} color */
function setLabelColor(color) { LABEL_STYLE.fill = color; }

/**
 * Ajusta os parâmetros de LOD em runtime.
 * @param {{ noEdgeScale?, simpleScale?, noEdgeCount?, simpleCount?, capLOD1?, capLOD2? }} cfg
 */
function setLODConfig(cfg = {}) {
    if (cfg.noEdgeScale    != null) LOD_NO_EDGE_SCALE       = cfg.noEdgeScale;
    if (cfg.simpleScale    != null) LOD_SIMPLE_SCALE        = cfg.simpleScale;
    if (cfg.noEdgeCount    != null) LOD_NO_EDGE_COUNT       = cfg.noEdgeCount;
    if (cfg.simpleCount    != null) LOD_SIMPLE_COUNT        = cfg.simpleCount;
    if (cfg.capLOD1        != null) MAX_EDGE_DRAWS[1]       = cfg.capLOD1;
    if (cfg.capLOD2        != null) MAX_EDGE_DRAWS[2]       = cfg.capLOD2;
    if (cfg.nodeLabelScale  != null) LOD_NODE_LABEL_SCALE   = cfg.nodeLabelScale;
    if (cfg.nodeSimpleScale != null) LOD_NODE_SIMPLE_SCALE  = cfg.nodeSimpleScale;
    // Force re-evaluate node quality in case thresholds changed
    _currentNodeQuality = -1;
    _applyNodeLOD();
    markEdgeDirty();
}

/**
 * Activa/desactiva o modo hover-edge.
 * Quando activo, apenas as arestas do vértice sob o cursor são desenhadas.
 * @param {boolean} enabled
 */
function setHoverEdgeMode(enabled) {
    _hoverEdgeMode = !!enabled;
    if (!_hoverEdgeMode) _hoveredNodeId = null;
    markEdgeDirty();
}

/** Retorna os valores atuais de LOD para leitura. */
function getLODConfig() {
    return {
        noEdgeScale:     LOD_NO_EDGE_SCALE,
        simpleScale:     LOD_SIMPLE_SCALE,
        noEdgeCount:     LOD_NO_EDGE_COUNT,
        simpleCount:     LOD_SIMPLE_COUNT,
        capLOD1:         MAX_EDGE_DRAWS[1],
        capLOD2:         MAX_EDGE_DRAWS[2],
        nodeLabelScale:  LOD_NODE_LABEL_SCALE,
        nodeSimpleScale: LOD_NODE_SIMPLE_SCALE,
    };
}

// ─── Public API ───────────────────────────────────────────────────────────────

export {
    init,
    addNode,
    addEdge,
    loadGraph,
    clearGraph,
    createRandomGraph,
    exportPajek,
    exportJson,
    resetCamera,
    setNodeColor,
    setNodeBorderColor,
    setEdgeColor,
    setLabelColor,
    setLODConfig,
    getLODConfig,
    setHoverEdgeMode,
    markVPDirty,
    markEdgeDirty,
    markDirty,
};
