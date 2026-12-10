/* tower.h: unified multi-scale Renormalization Tower across sequences (text/code/logic), spatial vision (edges/parts/depth),
 * and proper-time cross-modal speech <-> text (docs/RENORMALIZATION_TOWER.md).
 *
 * Pure unsigned C23 + NVPTX (zero floats, zero RNG/hashes, zero signed types, zero fixed-width words, zero literals beyond 0/1).
 */
#ifndef TOWER_H
#define TOWER_H

#include "card/card.h"
#include "holon/holon.h"
#include "number/number.h"
#include "simplex/simplex.h"
#include "wave/wave.h"

#include <stdbool.h>
#include <stddef.h>

/* ---- Card kernel operands (tower.c and tower.card.c) --------------------------------------------------------------------- */

typedef struct {
    size_t width, height, channels;
    size_t pixels;                          /* [height * width * channels] unsigned channel intensities */
    size_t out_gx, out_gy, out_gd1, out_gd2;/* [height * width] unsigned opposing-flux magnitudes per orientation */
    size_t out_mag, out_ori;                /* [height * width] total edge flux & dominant orientation (0..3) */
} TowerEdgeOps;

typedef struct {
    size_t width, height, max_disp, radius;
    size_t left_px, right_px;               /* [height * width] grayscale/intensity fields */
    size_t out_disp;                        /* [height * width] best horizontal disparity in [0..max_disp] */
} TowerStereoOps;

extern const CardLane tower_lanes[];

/* ---- 1. Multi-Scale Sequence Tower (Scale 0 bytes <-> Scale 1 units/words <-> Scale 2 topic + inline Scope/Logic) -------- */

typedef struct {
    /* Lossless dynamic prefix trie mapping raw fine spans -> compact Scale-1 unit IDs (zero hashing!) */
    size_t *t_sym, *t_child, *t_sib, *t_unit;
    size_t n_nodes, node_cap;

    size_t *unit_off, *unit_len, *unit_cnt;
    size_t n_units, unit_cap;
    size_t *unit_bytes;
    size_t n_ubytes, ubyte_cap;

    /* Unsupervised structural boundary table */
    size_t sep_sym, rec_sym;
    size_t *bnd_syms;
    size_t n_bnd, bnd_cap;

    /* Coupled multi-scale cavities */
    WavePortCavity s0; /* Scale 0: fine byte/symbol coincidence + time-reversal cavity */
    WavePortCavity s1; /* Scale 1: coarse morpheme/word/identifier cavity */

    /* Scale 2: slow standing-wave topic resonance over Scale-1 content units */
    WaveSparse **topic_e;
    size_t *topic_len, *topic_cap, *topic_tot;
    size_t topic_ucap;
    size_t *win_u;
    size_t win_len, win_cap, win_pos;
    size_t total_u1;

    /* Optional inline structural Scope & carry-borrow Logic attached to the same writing step */
    HolonLogic logic;
    HolonScope scope;
    bool has_logic, has_scope;

    /* Active Scale-0 accumulator for online lifting */
    size_t *cur_span;
    size_t cur_len, cur_cap;
} SeqTower;

void seq_tower_init(SeqTower *T, size_t rec_sym);
void seq_tower_free(SeqTower *T);
void seq_tower_reset(SeqTower *T);

/* Ingest raw stream: discovers boundaries, builds Scale 0 + Scale 1 + Scale 2 simultaneously. */
void seq_tower_ingest(SeqTower *T, const size_t *stream, size_t n, bool enable_logic);

/* Evaluate held-out next-byte AND next-unit hit rates without learning. */
void seq_tower_eval_heldout(SeqTower *T, const size_t *stream, size_t n,
                            size_t *out_s0_hits, size_t *out_s0_tot, size_t *out_s1_hits, size_t *out_s1_tot);

/* Open-loop multi-scale generation (Scale 2 topic -> Scale 1 unit -> Scale 0 symbols, with inline arithmetic/scope!).
 * Optionally prime from prompt[0..n_prompt-1]. Returns number of output symbols written. */
size_t seq_tower_generate(SeqTower *T, const size_t *prompt, size_t n_prompt, size_t *out, size_t max_out);

/* ---- 2. Spatial Vision Tower (Edges, Corners, T-Junction Occlusion Depth, Compositional Parts, Stereo Depth) ------------- */

typedef enum {
    JUNC_NONE = 0,
    JUNC_END = 1,    /* 1 arm: stroke tip / line endpoint */
    JUNC_EDGE,       /* 2 collinear arms: smooth contour */
    JUNC_CORNER,     /* 2 bent arms: L-junction / corner */
    JUNC_T,          /* 3 arms (2 collinear + 1 terminating stem): occlusion boundary */
    JUNC_X           /* >= 4 arms: stroke crossing */
} JunctionKind;

typedef struct {
    size_t width, height, channels;
    size_t *gx, *gy, *gd1, *gd2; /* [H * W] 4-orientation unsigned opposing-flux magnitudes */
    size_t *mag, *ori;           /* [H * W] total edge flux & dominant orientation */
    size_t *junc;                /* [H * W] JunctionKind */
    size_t *t_front_r, *t_front_c; /* [H * W] border-ownership FRONT sample coords for JUNC_T */
    size_t *t_back_r, *t_back_c;   /* [H * W] border-ownership BACK sample coords for JUNC_T */
    size_t edge_thresh;
    size_t n_end, n_edge, n_corner, n_t, n_x;
} EdgeField;

void edge_field_init(EdgeField *ef, size_t width, size_t height, size_t channels);
void edge_field_free(EdgeField *ef);

/* Extract Scale-0 opposing-flux oriented edge field (on card if attached) + structural junction topology. */
void vision_extract_edges(const size_t *pixels, size_t width, size_t height, size_t channels, Card *card, EdgeField *ef);

/* Monocular occlusion depth recovery from T-junction border ownership: assigns connected surface region IDs and
 * topological front-to-back depth ranks (0 = frontmost occluder, higher = deeper/background).
 * Returns number of non-background foreground surfaces ordered. */
size_t vision_occlusion_depth(const size_t *pixels, const EdgeField *ef, size_t *out_region, size_t *out_depth,
                              size_t *out_t_votes);

/* Binocular stereo disparity depth sweep (identical on CPU and RTX 4080 SUPER via tower_stereo_depth_sweep). */
void vision_stereo_depth(const size_t *left_px, const size_t *right_px, size_t width, size_t height,
                         size_t max_disp, Card *card, size_t *out_disp);

/* Scale 1 & Scale 2 Compositional Visual Part Constellation */
typedef struct {
    size_t part_id, gr, gc; /* Scale-1 part mode index + coarse spatial grid cell */
} PartToken;

typedef struct {
    PartToken *toks;
    size_t len, cap;
    size_t n_end, n_corner, n_t, n_x;
    size_t label; /* optional external label used ONLY for evaluation prototypes, never in unsupervised part discovery */
} PartConstellation;

typedef struct {
    size_t width, height, channels;
    size_t patch_sz, stride, grid_dim;
    WaveCavity part_cav;   /* Scale-1 compositional edge-part dictionary (runs on card if attached!) */
    size_t stress_thresh;
    Card *card;
} VisionField;

void vision_field_init(VisionField *vf, size_t width, size_t height, size_t channels, Card *card);
void vision_field_free(VisionField *vf);

/* Unsupervised Scale-1 visual part discovery across a stream of raw frames (zero labels!). */
void vision_field_learn_parts(VisionField *vf, const size_t *frames, size_t n_frames);

/* Encode any unseen image into its Scale-2 spatial part constellation + Scale-0 junction topology. */
void vision_field_encode(VisionField *vf, const size_t *frame, PartConstellation *out);
void part_constellation_free(PartConstellation *pc);

/* Translation- and occlusion-tolerant constructive overlap score between two Scale-2 part constellations (within +-1 grid cell). */
size_t vision_constellation_match(const PartConstellation *a, const PartConstellation *b);

/* ---- 3. Multi-Scale Proper-Time Audio <-> Text Bridge (SeqTower + Vocal Tract + Monotonic DP Warping) -------------------- */

typedef struct {
    SeqTower text;      /* Multi-scale coherent text Tower (Scales 0, 1, 2) */
    HolonSpeech2 audio; /* Single-speaker vocal-tract + syllable Holarchy (card-accelerated) */

    WaveSparse **t2a;   /* [t2a_vcap] cross-modal conductance per Scale-0 text vertex -> audio mode */
    size_t *t2a_len, *t2a_cap_e, *t2a_tot;
    size_t *dwell_sum, *dwell_cnt; /* learned packet dwell duration per text vertex from monotonic warping! */
    size_t t2a_vcap;

    size_t total_active_pkts, total_text_chars;
    size_t pause_mode, pause_rms;
} CrossBridge;

void cross_bridge_init(CrossBridge *B, Card *card);
void cross_bridge_free(CrossBridge *B);

/* Pass 1: settle single-speaker vocal-tract modes (calibrated for sharp formants + dense transitions). */
void cross_bridge_feed_audio(CrossBridge *B, const size_t *pcm, size_t n_pcm);

/* Pass 2: initial alignment via intrinsic cumulative active wave energy E_cum(t). */
void cross_bridge_pair_energy(CrossBridge *B, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt);

/* Pass 3: refine alignment across utterance batch via exact integer monotonic DP proper-time warping & learned dwells! */
void cross_bridge_refine_monotonic(CrossBridge *B, const size_t *const *pcms, const size_t *n_pcms,
                                   const size_t *const *txts, const size_t *n_txts, size_t n_utts);

/* Held-out cross-modal resonance score (zero learning; uses exact monotonic proper-time alignment!). */
size_t cross_bridge_score(CrossBridge *B, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt);

/* Coherent multi-scale speech generation: SeqTower writes fluent multi-clause text -> learned context dwells +
 * refined monotonic t2a bridge steer vocal tract smoothly! Returns number of characters generated. */
size_t cross_bridge_generate(CrossBridge *B, const size_t *prompt, size_t n_prompt,
                             size_t *out_txt, size_t max_txt, size_t *out_pcm, size_t n_out_pcm);

#endif
