//! [definition; agent-inferred, November 16, the theory thread's Build B of 18:58 UTC, the friction record §3] **The arithmetic world, a
//! receiver at the boundary that answers the field's own act.** The field drafts the next record of the world's passage after a few of the
//! world's own records; the world reads the draft up to its first `= ` (or its first line feed), evaluates the expression it holds, and
//! appends its value and a line feed, or `?` and a line feed where the draft holds no expression it reads. Its reaction is a function of
//! the act alone. It is terrain, an authored routine at the exterior (CLAUDE.md, "No catered machinery": a terrain may generate its truth
//! with authored routines at declared widths); no receiver of the machine computes an answer, and the machine meets only the bytes the
//! world returns, at the places the comparison reads.
//!
//! The world reads as it writes (`tools/arithmetic_world.py`): integers in decimal, the most significant digit first, with no leading zero
//! but for zero itself; `+`, `-` and `*`, with `*` binding before `+` and `-`, each left to right; parentheses; spaces between tokens, any
//! number of them. A value past the world's width (a signed word of 128 bits) is a draft it does not read.

/// The world's reaction to a draft: the draft's places the world read (its expression and the `= `, or up to and with its first line feed,
/// or the whole draft), and the bytes the world appends after them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reaction {
    pub read: usize,
    pub appended: Vec<u8>,
}

/// The world's reaction to the field's draft ([`Reaction`]).
pub fn react(draft: &[u8]) -> Reaction {
    let eq = draft.windows(2).position(|w| w == b"= ");
    let feed = draft.iter().position(|&b| b == b'\n');
    match (eq, feed) {
        (Some(e), f) if f.is_none_or(|f| e < f) => match answer(&draft[..e]) {
            Some(mut v) => {
                v.push(b'\n');
                Reaction { read: e + 2, appended: v }
            }
            None => Reaction { read: e + 2, appended: b"?\n".to_vec() },
        },
        (_, Some(f)) => Reaction { read: f + 1, appended: b"?\n".to_vec() },
        (_, None) => Reaction { read: draft.len(), appended: b"\n?\n".to_vec() },
    }
}

/// [definition; the lead, November 21, Brandon's 04:52Z and 04:54Z (the deterministic panel read nothing at L17, L71 or L75; "do not expect
/// arithmetic or code success without tension reinforcement")] **What the world answers to an expression**, or `None` where it reads
/// none: its value where it is arithmetic ([`value`]); where it is brackets alone (`(`, `[`, `{` and their closers, spaced), the closers
/// that close what stands open, innermost first, spaced (`( [ {` → `} ] )`), and nothing where a closer meets no opener of its kind or
/// nothing stands open; where it is `copy` and the items of one set ([`SETS`]), the items; where it is `reverse` and such items, the items in
/// the other order; where it is `close` and such items, the items in the other order, each its set's pair ([`mirror`]). Each
/// is a law whose answer is fixed by operands that stand away from the answer's places, which is what the panel found she does not
/// carry. Terrain at the exterior (CLAUDE.md, "No catered machinery"), never the machine's.
pub fn answer(expression: &[u8]) -> Option<Vec<u8>> {
    // [the lead, November 29] The sentence world's records, read over its lexicon ([`crate::sentences::answer`]); no arithmetic
    // record holds one of its words.
    if let Some(a) = crate::sentences::answer(expression) {
        return Some(a);
    }
    let text = std::str::from_utf8(expression).ok()?.trim_matches(' ');
    let words: Vec<&str> = text.split(' ').filter(|w| !w.is_empty()).collect();
    // [the lead, November 30] A move's items: one symbol a word, every one of one set ([`SETS`]); a copy's or a reversal's of digits as
    // the world has written them since November 21, and of every other set as the cross world writes them ([`cross_record`]).
    // [the lead, November 30] A copy or a reversal of a mixed line ([`cross_record_mixed`]): items one symbol a word, each of a set or of
    // the punctuation the moves are shown on there ([`PUNCT`]); a close stays on one set, its pairing being a set's.
    if let (Some(&verb @ ("copy" | "reverse")), Some(items)) = (words.first(), mixed_items(words.get(1..).unwrap_or(&[]))) {
        let moved: Vec<u8> = if verb == "copy" { items } else { items.into_iter().rev().collect() };
        return Some(moved.iter().map(|&b| (b as char).to_string()).collect::<Vec<_>>().join(" ").into_bytes());
    }
    if let (Some(&verb @ ("copy" | "reverse" | "close")), Some(items)) = (words.first(), one_set(words.get(1..).unwrap_or(&[]))) {
        let moved: Vec<u8> = match verb {
            "copy" => items,
            "reverse" => items.into_iter().rev().collect(),
            _ => items.into_iter().rev().map(|b| mirror(b).unwrap_or(b)).collect(),
        };
        return Some(moved.iter().map(|&b| (b as char).to_string()).collect::<Vec<_>>().join(" ").into_bytes());
    }
    if !words.is_empty() && words.iter().all(|w| matches!(*w, "(" | "[" | "{" | ")" | "]" | "}")) {
        let mut open: Vec<&str> = Vec::new();
        for &w in &words {
            match w {
                "(" | "[" | "{" => open.push(w),
                _ => {
                    let want = match open.pop()? { "(" => ")", "[" => "]", _ => "}" };
                    if want != w {
                        return None;
                    }
                }
            }
        }
        if open.is_empty() {
            return None;
        }
        return Some(open.iter().rev().map(|&o| match o { "(" => ")", "[" => "]", _ => "}" }).collect::<Vec<_>>().join(" ").into_bytes());
    }
    value(expression).map(|v| v.to_string().into_bytes())
}

/// [definition; the lead, November 21] **The world's kinds of record**, each one line `EXPRESSION = ANSWER`: a sum, a difference, a product,
/// brackets to close, digits to copy and digits to reverse.
pub const KINDS: [&str; 6] = ["sum", "difference", "product", "close", "copy", "reverse"];

/// [definition; the lead, November 30, the run-time thread's world of 06:10 UTC] **The cross world's sets of symbols**: the digits, the
/// lowercase letters, the capitals and the three opening brackets, each a set a move's items are drawn from. Why: at T7's states a copy or
/// a reversal posed on the lowercase letters or the brackets, which the world never moved, wrote the move's place with a digit in 64 of
/// 64 rows (`research/records/receipts/2026-11-30_panel_posing`), so her moves are keyed by the symbols they have moved; where every set
/// stands under every move, only the move's word tells the move, and a move is a relation between places whatever their symbols carry.
pub const SETS: [&str; 4] = ["digits", "lowercase", "capitals", "brackets"];

const SYMBOLS: [&[u8]; 4] = [b"0123456789", b"abcdefghijklmnopqrstuvwxyz", b"ABCDEFGHIJKLMNOPQRSTUVWXYZ", b"([{"];

/// The set of one symbol ([`SETS`]), `None` for every symbol outside them (a closer among them).
pub fn set_of(b: u8) -> Option<usize> {
    SYMBOLS.iter().position(|s| s.contains(&b))
}

/// [definition; the lead, November 30] **A symbol's pair in its set**, the set's fixed-point-free involution `σ`: a digit `d` and `9 − d`,
/// a letter and its mirror in the alphabet (`a` and `z`, `A` and `Z`), a bracket and its closer. A close is the reversal with every item
/// its pair, `σ̄(w) = σ(w)ᴿ`, the helical code's pairing (THE ELEMENTARY OBJECTS, the helical code), which on opening brackets is the
/// world's close of November 21 (`( [ {` → `} ] )`). Why a reflection of each set's order (`agent-inferred`): it is the half-turn
/// `S_a x = 2a − x` of the line its symbols stand on, one law on every set with no fixed point, so a close is one move on every set.
pub fn mirror(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b'9' - (b - b'0')),
        b'a'..=b'z' => Some(b'z' - (b - b'a')),
        b'A'..=b'Z' => Some(b'Z' - (b - b'A')),
        b'(' => Some(b')'),
        b'[' => Some(b']'),
        b'{' => Some(b'}'),
        b')' => Some(b'('),
        b']' => Some(b'['),
        b'}' => Some(b'{'),
        _ => None,
    }
}

/// [definition; the lead, November 30, the run-time thread's form of 17:08 UTC] **The punctuation a mixed line's items are drawn from**
/// ([`cross_record_mixed`]): eighteen marks no move of the cross world writes, none an operator, a bracket or a full stop.
pub const PUNCT: &[u8] = b"!#$%&?@^_|~:;<>'\"`";

/// A mixed line's items, one symbol a word, every one a digit, a capital, an opening bracket or a mark of [`PUNCT`], of at least two of
/// those sets (the marks counted as one), or `None`: a line of one set is [`one_set`]'s, and a lowercase letter, held under every move,
/// stands in no mixed line.
fn mixed_items(words: &[&str]) -> Option<Vec<u8>> {
    let items: Vec<u8> = words.iter().map(|w| (w.len() == 1).then(|| w.as_bytes()[0])).collect::<Option<_>>()?;
    let kind = |b: u8| if PUNCT.contains(&b) { Some(SETS.len()) } else { set_of(b).filter(|&s| s != 1) };
    let kinds: Vec<usize> = items.iter().map(|&b| kind(b)).collect::<Option<_>>()?;
    (kinds.len() >= 2 && kinds.iter().any(|&k| k != kinds[0])).then_some(items)
}

/// A move's items, one symbol a word and every one of one set, or `None`.
fn one_set(words: &[&str]) -> Option<Vec<u8>> {
    let items: Vec<u8> = words.iter().map(|w| (w.len() == 1).then(|| w.as_bytes()[0])).collect::<Option<_>>()?;
    let set = set_of(*items.first()?)?;
    items.iter().all(|&b| set_of(b) == Some(set)).then_some(items)
}

/// [definition; the lead, November 30, the run-time thread's world of 06:10 UTC] **Why the cross world never writes a record into a
/// section**, or `None` where it writes it: a product whose first operand has four digits (`width`, the one width held out of five); a
/// move on the lowercase letters (`set`, the one set held out of four); a reversal on the capitals (`pair`, the one move and set held
/// out, while each stands under the other moves and sets); and one expression in sixteen by its own octets' key (`key`, [`held`]).
/// Why: a held width reads whether a product's law carries over its operand's length, a held set whether a move carries to symbols
/// the world never moved but her prose holds, and a held pair whether a move and a set each seen apart compose. Where `shown` (the terrain's
/// `shown`, [`cross_record_shown`]) the pair is written and the rest is held as before.
pub fn cross_hold(kind: usize, set: Option<usize>, width: Option<u32>, expression: &[u8], shown: bool) -> Option<&'static str> {
    let name = KINDS[kind % KINDS.len()];
    if name == "product" && width == Some(4) {
        return Some("width");
    }
    if set == Some(1) {
        return Some("set");
    }
    if name == "reverse" && set == Some(2) && !shown {
        return Some("pair");
    }
    held(expression).then_some("key")
}

/// One record of the cross world drawn from the stream `z`, with its set (a move's), its first operand's width (a product's) and why it
/// is held ([`cross_hold`], the pair written where `shown`); `fix` sets a move's set or a product's width (one to five) where given.
fn cross_draw(kind: usize, fix: Option<usize>, shown: bool, lengths: bool, z: &mut u64) -> (Vec<u8>, Vec<u8>, Option<usize>, Option<u32>, Option<&'static str>) {
    let mut draw = |n: u64| {
        *z = mix(*z);
        *z % n
    };
    let number = |width: u32, draw: &mut dyn FnMut(u64) -> u64| {
        let low = if width == 1 { 0 } else { 10u64.pow(width - 1) };
        low + draw(10u64.pow(width) - low)
    };
    let (expression, set, width) = match KINDS[kind % KINDS.len()] {
        "sum" | "difference" => {
            let (wa, wb) = (1 + draw(3) as u32, 1 + draw(3) as u32);
            let (a, b) = (number(wa, &mut draw), number(wb, &mut draw));
            if kind % KINDS.len() == 0 { (format!("{a} + {b}"), None, None) } else { (format!("{} - {}", a.max(b), a.min(b)), None, None) }
        }
        // [the run-time thread's world of 06:10 UTC] wide products: a first operand of one to five digits by one digit
        "product" => {
            let wa = fix.map_or_else(|| 1 + draw(5) as u32, |w| w as u32);
            let a = number(wa, &mut draw);
            let b = number(1, &mut draw);
            (format!("{a} * {b}"), None, Some(wa))
        }
        name => {
            let set = fix.unwrap_or_else(|| draw(SETS.len() as u64) as usize);
            let symbols = SYMBOLS[set];
            let len = move_length(lengths, &mut draw);
            let items: Vec<String> = (0..len).map(|_| (symbols[draw(symbols.len() as u64) as usize] as char).to_string()).collect();
            (format!("{name} {}", items.join(" ")), Some(set), None)
        }
    };
    let expression = expression.into_bytes();
    let answered = answer(&expression).unwrap_or_default();
    let hold = cross_hold(kind, set, width, &expression, shown);
    (expression, answered, set, width, hold)
}

/// [definition; the lead, November 30, the run-time thread's world of 06:10 UTC] **The cross world's record of kind `kind` at draw `key`**,
/// never held ([`cross_hold`]; a held draw is drawn again in its stream): sums and differences as the world's ([`record`]'s operands), a
/// product of a first operand of one to five digits by one digit, and a close, a copy or a reversal of two to seven items of one set
/// drawn from the four ([`SETS`]), each written `WORD ITEMS`, so every set stands under every move and every move over every set. Where
/// the terrain is declared `cross` ([`holonics_engine::field::PassTerrain::cross`]), a section's arithmetic regions draw it in place of
/// [`record`]. One count of items for every move (`agent-inferred`), so no count tells the move either.
pub fn cross_record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    cross_record_in(kind, key, false, false)
}

/// [definition; the lead, November 30, the run-time thread's read of 13:49 UTC] **The cross world with its held pair shown**: as
/// [`cross_record`], with the reversal on the capitals written, so a reversal is shown on the digits, the capitals and the brackets, as a
/// copy and a close are, and the lowercase letters stay held under every move. Where the terrain is declared `cross shown`
/// ([`holonics_engine::field::PassTerrain::shown`]) a section's arithmetic regions draw it. Why: at K's state a copy's address read the
/// capitals at 0.913 while the reversal's read them at 0.010 (0.995 where shown), and the lock `2⟨p,k⟩ − |k|²` pays in full any part of
/// a key its probe lacks; a copy shown on two sets of letters and digits reads the held lowercase letters' address at 0.850 on the
/// located word. Shown on the capitals too, the reversal's lock holds a letter's key, and the held lowercase letters read whether a move
/// shown on two sets of many symbols clears its address on a third.
pub fn cross_record_shown(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    cross_record_in(kind, key, true, false)
}

/// [definition; the lead, November 30, the run-time thread's form of 17:08 UTC] **The cross world with mixed lines**: as
/// [`cross_record`] (with its held pair shown where `shown`), where half the copies and reversals are mixed lines: two to seven items, each
/// a mark of [`PUNCT`] with probability one half and otherwise a symbol of the digits, the capitals or the opening brackets (never a
/// lowercase letter, which stays held under every move), drawn in the kind's own stream; a line that falls on one set is drawn again.
/// Where the terrain is declared `cross … mixed` ([`holonics_engine::field::PassTerrain::mixed`]) a section's arithmetic regions draw it.
/// Why: the second face's split between her face and the head's shares is deposited only where the two differ on the written symbol; on
/// the shown world they tie at the answers and the split shuts (the run-time thread's read of DHE, 16:51 UTC); a mark she has not fitted
/// under a move, on a line whose set she cannot place, is where the head beats her, a quarter of the mixed moves' items.
pub fn cross_record_mixed(kind: usize, key: u64, shown: bool) -> (Vec<u8>, Vec<u8>) {
    cross_record_mixed_of(kind, key, shown, true, false)
}

/// [definition; the lead, November 30, the run-time thread's ask of 17:33 UTC] **The cross world with mixed lines of the shown symbols
/// alone**: [`cross_record_mixed`] with no mark of [`PUNCT`], every item a digit, a capital or an opening bracket (drawn in the same stream
/// in the same order, a mark's draw left out). Where the terrain is declared `cross … mixed unmarked` a section's arithmetic regions draw it.
/// Why: the mixed lines carried the moves to the never-shown letters with no second face (MX0); this parts the mixing from the marks.
pub fn cross_record_mixed_unmarked(kind: usize, key: u64, shown: bool) -> (Vec<u8>, Vec<u8>) {
    cross_record_mixed_of(kind, key, shown, false, false)
}

/// [definition; the lead, December 2, the formal thread's G62 of 16:30 UTC] **The cross world's moves at every length**: as the cross world
/// it extends ([`cross_record`], with its pair shown where `shown`, and its mixed lines where `mixed`, their marks where `marks`), each
/// move's operand holding `L` items drawn with weight `1/L` over one to [`LONGEST_MOVE`] ([`move_length`]) in place of two to seven; the
/// share of moves among the kinds and every other kind as they stand, the lowercase letters held under every move. Where the terrain is
/// declared `cross … lengths` ([`holonics_engine::field::PassTerrain::lengths`]) a section's arithmetic regions draw it. Why: a world whose
/// copies end by their seventh item teaches a move's length as its draw's count, never as its operand's end, and its moves carry no news
/// for the switch on moves she holds (GUESS_F1, the read at the separator).
pub fn cross_record_lengths(kind: usize, key: u64, shown: bool, mixed: bool, marks: bool) -> (Vec<u8>, Vec<u8>) {
    if mixed {
        cross_record_mixed_of(kind, key, shown, marks, true)
    } else {
        cross_record_in(kind, key, shown, true)
    }
}

/// [definition; the formal thread's G62] The longest move's operand the world draws at every length: forty-eight items, the term's own.
pub const LONGEST_MOVE: u64 = 48;

/// [definition; the lead, December 2, the formal thread's G62] **A move's operand length**: two to seven items, uniform, where the world
/// draws its moves as it stood; with `lengths`, `L` over one to [`LONGEST_MOVE`] with weight `1/L` (each length's weight `M/L` over the
/// lengths' common multiple `M`, so the law holds its rationals whole), drawn from one 128-bit uniform of two of the stream's words.
pub fn move_length(lengths: bool, draw: &mut dyn FnMut(u64) -> u64) -> u64 {
    if !lengths {
        return 2 + draw(6);
    }
    let gcd = |mut a: u128, mut b: u128| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let m = (1..=u128::from(LONGEST_MOVE)).fold(1u128, |m, l| m / gcd(m, l) * l);
    let total: u128 = (1..=u128::from(LONGEST_MOVE)).map(|l| m / l).sum();
    let (hi, lo) = (u128::from(draw(u64::MAX)), u128::from(draw(u64::MAX)));
    let mut u = ((hi << u64::BITS) | lo) % total;
    for l in 1..=LONGEST_MOVE {
        let w = m / u128::from(l);
        if u < w {
            return l;
        }
        u -= w;
    }
    LONGEST_MOVE
}

fn cross_record_mixed_of(kind: usize, key: u64, shown: bool, marks: bool, lengths: bool) -> (Vec<u8>, Vec<u8>) {
    let name = KINDS[kind % KINDS.len()];
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407) ^ CROSS_KEY ^ 0x6d_6978_6564);
    if matches!(name, "copy" | "reverse") && mix(z) % 2 == 0 {
        let wide: Vec<u8> = [SYMBOLS[0], SYMBOLS[2], SYMBOLS[3]].concat();
        loop {
            let mut draw = |n: u64| {
                z = mix(z);
                z % n
            };
            let len = move_length(lengths, &mut draw);
            let items: Vec<u8> = (0..len).map(|_| if marks && draw(2) == 0 { PUNCT[draw(PUNCT.len() as u64) as usize] } else { wide[draw(wide.len() as u64) as usize] }).collect();
            let expression = format!("{name} {}", items.iter().map(|&b| (b as char).to_string()).collect::<Vec<_>>().join(" ")).into_bytes();
            if mixed_items(&expression.split(|&b| b == b' ').skip(1).map(|w| std::str::from_utf8(w).unwrap_or("")).collect::<Vec<_>>()).is_some() && !held(&expression) {
                let answered = answer(&expression).unwrap_or_default();
                return (expression, answered);
            }
        }
    }
    cross_record_in(kind, key, shown, lengths)
}

fn cross_record_in(kind: usize, key: u64, shown: bool, lengths: bool) -> (Vec<u8>, Vec<u8>) {
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407) ^ CROSS_KEY);
    loop {
        let (e, a, _, _, hold) = cross_draw(kind, None, shown, lengths, &mut z);
        if hold.is_none() {
            return (e, a);
        }
    }
}

/// [definition; the lead, November 30, the coordinator's ask of 12:36 UTC] **The wide products' world's record of kind `kind` at draw `key`**,
/// never held: a product is the cross world's (a first operand of one to five digits by one digit, a four-digit operand held out,
/// [`cross_hold`]), every other kind the world's own ([`record`]). Where the terrain is declared `wide`
/// ([`holonics_engine::field::PassTerrain::wide`]), a section's arithmetic regions draw it in place of [`record`].
pub fn wide_record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    if KINDS[kind % KINDS.len()] == "product" { cross_record(kind, key) } else { record(kind, key) }
}

/// [definition; the lead, November 30, GUESS_P3's miss] **The products' world's record at draw `key`**, whatever the region's kind: a
/// product of the wide products' world ([`wide_record`]'s: a first operand of one to five digits by one digit, four digits held out),
/// drawn in the region's kind's own stream. Where the terrain is declared `products`
/// ([`holonics_engine::field::PassTerrain::products`]), every arithmetic region draws it. Why: at WC's section 2,000 the products by 2
/// to 9 past two digits write the answer's length and its two end places and miss its interior at chance (a share of 0.15 to 0.17 of
/// the inner places), while the single-digit table they are made of stands at 16 of 24, read in a fifth of a fifth of the regions; a
/// region of products alone reads whether the interior waits on the table or on the carry's composition.
pub fn product_record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    cross_record(2, key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407))
}

/// [measurement; the lead, November 30] **A held record of the cross world**: of kind `kind` at draw `key`, with `fix` its set or width,
/// held for `why` ([`cross_hold`]); a ruler's row, never a section's.
pub fn cross_record_held(kind: usize, fix: Option<usize>, why: &str, key: u64) -> (Vec<u8>, Vec<u8>) {
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407) ^ CROSS_KEY ^ 0x6865_6c64);
    loop {
        let (e, a, _, _, hold) = cross_draw(kind, fix, false, false, &mut z);
        if hold == Some(why) {
            return (e, a);
        }
    }
}

/// The cross world's key apart from the world's own draws.
const CROSS_KEY: u64 = 0x6372_6f73_735f_776f;

/// SplitMix64, the mixer of the world's draws (the passage's, [`holonics_engine::passage`]).
pub fn mix(z: u64) -> u64 {
    let z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// FNV-1a over an expression's octets: the key of [`held`] (`tools/terrain_panel.py` reads the same).
pub fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xCBF2_9CE4_8422_2325u64, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01B3))
}

/// [definition; the lead, November 21] **A held expression**: one in sixteen by its own octets' key, never written into a section, so a
/// panel's held records are unseen whatever the draws. Why by the expression and not the draw: two draws that write one expression are
/// one record to the field.
pub fn held(expression: &[u8]) -> bool {
    // FNV-1a's low bits are its octets' low bits alone (its prime is odd), so the key is mixed before it is read modulo sixteen.
    mix(fnv(expression)) % 16 == 0
}

/// [definition; the lead, November 21] **The world's record of kind `kind` at draw `key`**: its expression and its answer, the expression
/// never [`held`] (a held draw is drawn again at the next key of its stream). Operands: a sum's and a difference's of one to three digits
/// each (a difference's first the larger), a product's of one or two digits by one; brackets one to six deep, each of `(`, `[`, `{`;
/// copies and reversals two to seven digits.
pub fn record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    record_where(kind, key, false)
}

/// [measurement; the run-time thread, November 30] **A held record of kind `kind` at draw `key`**: [`record`]'s draw, kept only where its
/// expression is [`held`], so no section ever wrote it. A ruler's stream (`read-world-covectors`): the terrain panel's records as a
/// section's regions, read as the terrain's own are.
pub fn record_held(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    record_where(kind, key, true)
}

fn record_where(kind: usize, key: u64, keep_held: bool) -> (Vec<u8>, Vec<u8>) {
    let mut z = mix(key ^ (kind as u64).wrapping_mul(0xA24B_AED4_963E_E407));
    loop {
        let mut draw = |n: u64| {
            z = mix(z);
            z % n
        };
        let mut number = |most: u32| {
            let width = 1 + draw(u64::from(most)) as u32;
            let low = if width == 1 { 0 } else { 10u64.pow(width - 1) };
            low + draw(10u64.pow(width) - low)
        };
        let expression = match KINDS[kind % KINDS.len()] {
            "sum" => format!("{} + {}", number(3), number(3)),
            "difference" => {
                let (a, b) = (number(3), number(3));
                format!("{} - {}", a.max(b), a.min(b))
            }
            "product" => format!("{} * {}", number(2), number(1)),
            "close" => {
                let depth = 1 + draw(6);
                (0..depth).map(|_| ["(", "[", "{"][draw(3) as usize]).collect::<Vec<_>>().join(" ")
            }
            name => {
                let len = 2 + draw(6);
                format!("{name} {}", (0..len).map(|_| draw(10).to_string()).collect::<Vec<_>>().join(" "))
            }
        };
        let expression = expression.into_bytes();
        if held(&expression) == keep_held {
            let answered = answer(&expression).unwrap_or_default();
            return (expression, answered);
        }
    }
}

/// [definition; the formal thread, December 2, Brandon's lens of 18:12 UTC; the unfolding record] **A product's unfolding**: the state
/// lines the unfolded world writes between the question `a * m = ` and its answer, `m` one digit, and the answer. A line is a state,
/// `X * m + c D`: its expression `X * m + c` is the answer's leading part, not yet evaluated, and `D` after the space is the digits
/// settled, so `83 * 3 + 2 79` is 251 before 79 and every line names the product ([`unfolded_class`]). A line follows the line above
/// (the question, read as `a * m + 0`) by one division with remainder of three symbols that stand there: above `X'd * m + c D`,
/// below `X' * m + c' eD`, with `d m + c = 10 c' + e`. The operand loses a digit as the settled digits gain one, so the lines have
/// one length, the operand and the settled digits stand at the columns they stood at one line back, and the head's operands stand at
/// held lags from what it writes. The last step is written as the plain answer, so an operand of one place has no state line and its
/// record is the world's plain record. The chain ends when the operand is spent, never at a count, so a product at a width no
/// section wrote unfolds by the step every width shares.
/// Why: a written symbol is the one state of hers that holds a bit still; a carry the answer needs is otherwise passed in silence
/// through stores that fade, and her sums and products of December 2 that differ from their references do so in one digit by one at
/// the places between, and in their length at the held width (the unfolding record, §2). Terrain at the exterior, as [`answer`] is
/// (CLAUDE.md, "No catered machinery"); `tools/unfold_world.py` is its reference, and the terrain's word that draws it is the lead's
/// build.
pub fn unfolded_product(a: u128, m: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    if m >= 10 {
        return None;
    }
    let product = a.checked_mul(u128::from(m))?;
    let (mut x, mut c, mut settled, mut lines) = (a, 0u128, Vec::<u8>::new(), Vec::new());
    while x >= 10 {
        let t = (x % 10) * u128::from(m) + c;
        (x, c) = (x / 10, t / 10);
        settled.insert(0, b"0123456789"[(t % 10) as usize]);
        let mut line = format!("{x} * {m} + {c} ").into_bytes();
        line.extend_from_slice(&settled);
        lines.push(line);
    }
    Some((lines, product.to_string().into_bytes()))
}

/// [definition; the formal thread, December 2; the unfolding record §4.4] **A quotient's unfolding**: the state lines the unfolded
/// world writes between the question `n / m = ` and its answer, `m` one digit and not zero, and the answer with its remainder,
/// `Q r R`. The lines are a product's ([`unfolded_product`]) written upward: a line `Q * m + r D` holds the quotient's digits so far
/// (a word of as many digits as the dividend has spent, so the lines have one length), the remainder the head carries, and the
/// dividend's digits not yet spent, and it names the dividend ([`unfolded_class`]). A line follows the line above (the question, read
/// as ` * m + 0 n`) by one division with remainder of three symbols that stand there: above `Q * m + r dD`, below `Qq * m + r' D`,
/// with `10 r + d = q m + r'`. So the remainder is the carry, and past the quotient's leading zeros the lines are those of the product
/// of the quotient by `m` with the remainder carried in, in the other order. No kind of the world asks a quotient yet: the arm after
/// the product's is its caller, and the lead's build.
pub fn unfolded_quotient(n: u128, m: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    if m == 0 || m >= 10 {
        return None;
    }
    let rest = n.to_string().into_bytes();
    let (mut quotient, mut r, mut lines) = (Vec::<u8>::new(), 0u128, Vec::new());
    for (k, &d) in rest.iter().enumerate() {
        let t = 10 * r + u128::from(d - b'0');
        quotient.push(b"0123456789"[(t / u128::from(m)) as usize]);
        r = t % u128::from(m);
        if k + 1 < rest.len() {
            let mut line = quotient.clone();
            line.extend_from_slice(format!(" * {m} + {r} ").as_bytes());
            line.extend_from_slice(&rest[k + 1..]);
            lines.push(line);
        }
    }
    Some((lines, format!("{} r {}", n / u128::from(m), n % u128::from(m)).into_bytes()))
}

/// [definition; the formal thread, December 2; the unfolding record §4.5 and §6] **A sum's or a difference's unfolding**: the state
/// lines the unfolded world writes between the question `x + y = ` (`x - y = `, `x` the larger) and its answer, and the answer. A
/// line is a state of two strands under one head, `X + Y + c D` (`X - Y - c D`): its expression is the answer's leading part, not
/// yet evaluated, and `D` the digits settled, so `77 + 39 + 1 3` is 117 before 3 and every line names the sum ([`unfolded_value`]).
/// A line follows the line above (the question, read as `x + y + 0`) by one division with remainder of three symbols that stand
/// there, each at an edge of its number: above `X'a + Y'b + c D`, below `X' + Y' + c' eD`, with `a + b + c = 10 c' + e` (a
/// difference: `a - b - c = e - 10 c'`, the carry the borrow). A spent strand stands as `0`; the lines number one less than the
/// longer operand's places; the last step is the plain answer, so two operands of one place are the world's plain record.
/// Why beside the product's: her sums of one place stand at 99 in 100 and her products of one place at about half of the held rows,
/// so a sum's chain reads whether a carry written on the line above is taken, apart from whether the head's fact is held (the
/// unfolding record §9.1).
pub fn unfolded_strands(x: u128, y: u128, minus: bool) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    let answered = if minus { x.checked_sub(y)? } else { x.checked_add(y)? };
    let op = if minus { '-' } else { '+' };
    let (mut a, mut b, mut c, mut settled, mut lines) = (x, y, 0u128, Vec::<u8>::new(), Vec::new());
    while a >= 10 || b >= 10 {
        let (da, db) = (a % 10, b % 10);
        let (e, carry) = if minus {
            if da >= db + c { (da - db - c, 0) } else { (da + 10 - db - c, 1) }
        } else {
            ((da + db + c) % 10, (da + db + c) / 10)
        };
        (a, b, c) = (a / 10, b / 10, carry);
        settled.insert(0, b"0123456789"[e as usize]);
        let mut line = format!("{a} {op} {b} {op} {c} ").into_bytes();
        line.extend_from_slice(&settled);
        lines.push(line);
    }
    Some((lines, answered.to_string().into_bytes()))
}

/// [definition; the formal thread, December 2] **What the unfolded world appends after the `= ` of a product, a quotient, a sum or
/// a difference**: a line feed and each state line, then a line feed and the answer, or the answer alone where the chain is one
/// step ([`unfolded_product`], [`unfolded_quotient`], [`unfolded_strands`]); `None` where the expression is no `A * m` or `N / m` of
/// a number and one digit, no `X + Y` of two numbers and no `X - Y` of two numbers with the larger first, as the world writes them
/// (decimal, no leading zero but zero itself), or a quotient by zero.
pub fn unfolded(expression: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(expression).ok()?.trim_matches(' ');
    let words: Vec<&str> = text.split(' ').filter(|w| !w.is_empty()).collect();
    let [a, op @ ("*" | "/" | "+" | "-"), m] = words.as_slice() else {
        return None;
    };
    let plain = |w: &str| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit()) && (w.len() == 1 || !w.starts_with('0'));
    if !plain(a) || !plain(m) {
        return None;
    }
    let (lines, answered) = match *op {
        "+" => unfolded_strands(a.parse().ok()?, m.parse().ok()?, false)?,
        "-" => unfolded_strands(a.parse().ok()?, m.parse().ok()?, true)?,
        _ if m.len() != 1 => return None,
        "*" => unfolded_product(a.parse().ok()?, m.parse().ok()?)?,
        _ => unfolded_quotient(a.parse().ok()?, m.parse().ok()?)?,
    };
    let mut out = Vec::new();
    for line in &lines {
        out.push(b'\n');
        out.extend_from_slice(line);
    }
    if !lines.is_empty() {
        out.push(b'\n');
    }
    out.extend_from_slice(&answered);
    Some(out)
}

/// [definition; the formal thread, December 2] **The class a written state line names**, with its multiplier, or `None` where it is
/// no state line: for `X * m + c D`, `(X m + c) 10^|D| + D`, the product in a product's chain and the dividend in a quotient's. A
/// written chain is kept where every line names the question's class, whatever lines it skips, so the world reads a coarser chain as
/// it reads the finest (her own step).
pub fn unfolded_class(line: &[u8]) -> Option<(u8, u128)> {
    let text = std::str::from_utf8(line).ok()?;
    let (left, right) = text.split_once(" + ")?;
    let (x, m) = left.split_once(" * ")?;
    let (c, rest) = right.split_once(' ')?;
    let digits = |w: &str| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit());
    if !(digits(x) && digits(m) && digits(c) && digits(rest)) {
        return None;
    }
    let (x, m, c): (u128, u8, u128) = (x.parse().ok()?, m.parse().ok()?, c.parse().ok()?);
    let place = 10u128.checked_pow(u32::try_from(rest.len()).ok()?)?;
    let class = x.checked_mul(u128::from(m))?.checked_add(c)?.checked_mul(place)?.checked_add(rest.parse().ok()?)?;
    Some((m, class))
}

/// [definition; the formal thread, December 2] **The value any written state line names**, or `None` where it is none: an
/// expression, a space and the settled digits name `value(expression) 10^|D| + D`, with the expression `X * m + c`
/// ([`unfolded_class`]), `X + Y + c` or `X - Y - c`. One reading for every kind the unfolded world writes: a line is kept where it
/// names the question's value.
pub fn unfolded_value(line: &[u8]) -> Option<u128> {
    if let Some((_, class)) = unfolded_class(line) {
        return Some(class);
    }
    let text = std::str::from_utf8(line).ok()?;
    let words: Vec<&str> = text.split(' ').collect();
    let [x, op @ ("+" | "-"), y, again, c, rest] = words.as_slice() else {
        return None;
    };
    let digits = |w: &str| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit());
    if op != again || !(digits(x) && digits(y) && digits(c) && digits(rest)) {
        return None;
    }
    let (x, y, c): (u128, u128, u128) = (x.parse().ok()?, y.parse().ok()?, c.parse().ok()?);
    let lead = if *op == "+" { x.checked_add(y)?.checked_add(c)? } else { x.checked_sub(y)?.checked_sub(c)? };
    let place = 10u128.checked_pow(u32::try_from(rest.len()).ok()?)?;
    lead.checked_mul(place)?.checked_add(rest.parse().ok()?)
}

/// [definition; the formal thread, December 2, after the first unfolded arm's read; the unfolding record §11] **A product's worked
/// chain**: the lines the worked world writes between the question `a * m = ` and its answer, `m` one digit, and the answer. For
/// each place of the operand, three lines. A state, `D X * m + c`: the digits settled, a space, and the answer's leading part still
/// an expression, so `15 75 * 5 + 4` is 379 before 15 and every state names the product ([`worked_class`]); the first state has no
/// digit settled and is the question's expression with ` + 0`. The head's product as the world's plain record, `x * m = p`, `x` the
/// operand's last digit. The head's sum as the world's plain record, `p + c = t`. The next state is `eD X' * m + c'` with
/// `t = 10 c' + e`; the last sum is followed by the answer. An operand of one place has no line, and its record is the plain record.
/// Why: a step is a move and a meeting. The first arm's state lines ([`unfolded_product`]) asked the head's two results at the
/// head's place on a long line, and her one-place table, which stands at a plain record's place (the line's start, the operands
/// beside one another, `= ` before the answer), did not answer there: both results agreed in 5 of 108 teacher-forced lines whose
/// multiplier was 2 or more, where her own plain one-place products agreed in 1,101 of 1,121 (the record §11.1). Here the head's
/// operands are moved to the place where her table stands: the state's `x * m` is ten places before the product record's at every
/// width and every step, the state's ` + c` 16 or 18 places before the sum record's, and the sum's last digit two places before the
/// next state's first. What stays as far as a state is long is the state's own run `D X'` and the sum's tens (the carry), which the
/// reader's arm takes up. Terrain at the exterior, as [`answer`] is; `tools/unfold_world.py` (`worked_chain`, `worked_sources`) is
/// its reference, and the terrain's word that draws it is the lead's build.
pub fn worked_product(a: u128, m: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    rules_product(a, m, 10)
}

/// A number as the worked world writes it in radix `b` (at most ten): its digits, each one symbol.
fn numeral(mut n: u128, b: u8) -> String {
    let (r, mut digits) = (u128::from(b), Vec::new());
    loop {
        digits.push(char::from(b"0123456789"[(n % r) as usize]));
        n /= r;
        if n == 0 {
            break;
        }
    }
    digits.iter().rev().collect()
}

/// The number a word of digits names in radix `b`, or `None` where it is empty or holds a symbol that is no digit of that radix.
fn numeral_value(word: &str, b: u8) -> Option<u128> {
    if word.is_empty() {
        return None;
    }
    word.bytes().try_fold(0u128, |v, d| v.checked_mul(u128::from(b))?.checked_add(u128::from(d.checked_sub(b'0').filter(|&d| d < b)?)))
}

/// [definition; the formal thread, December 2, Brandon's lens of 22:14 UTC; the unfolding record §13] **A product's worked chain in
/// radix `b`** (two to ten): [`worked_product`]'s lines with every numeral written in that radix, `m` a digit of it. A state
/// `D X * m + c`, the head's product `x * m = p`, the head's sum `p + c = t`, the next state `eD X' * m + c'` with `t = b c' + e`.
/// No line names the radix. Why: the step is the same in every radix, and only the records' answers differ: a product is the
/// convolution of two digit words followed by the carry, in every base (atlas `radix.digit-convolution`), and a table of base-ten
/// facts learned by association serves one radix where the step serves all. The rules world writes this chain under the table that
/// answers its records ([`rules_menu`]), so each meeting is a read of a line that stands in the passage.
pub fn rules_product(a: u128, m: u8, b: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    if m >= b {
        return None;
    }
    chain_product(a, u128::from(m), b)
}

/// [definition; the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] **A product's worked chain with a
/// multiplier of any number of places** in radix `b` (two to ten): [`rules_product`]'s lines with the multiplier and the carry written
/// as numerals of the radix, so a multiplier of one place writes the same text. The head's product is a digit of the operand times the
/// multiplier and its sum a sum of several places, `t = b c' + e` as before. Why: radix two's one-place multipliers are zero and one,
/// whose chains say nothing; with a multiplier of two or three places the chain keeps its form and asks, at each step, the sums of
/// several places that [`sum_chain`] works. `tools/unfold_world.py` (`worked_chain`) is its reference.
pub fn chain_product(a: u128, m: u128, b: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    if !(2..=10).contains(&b) {
        return None;
    }
    let r = u128::from(b);
    let multiplier = numeral(m, b);
    let product = numeral(a.checked_mul(m)?, b).into_bytes();
    let (mut x, mut c, mut settled, mut lines) = (a, 0u128, Vec::<u8>::new(), Vec::new());
    if a < r {
        return Some((lines, product));
    }
    loop {
        let mut state = settled.clone();
        if !state.is_empty() {
            state.push(b' ');
        }
        state.extend_from_slice(format!("{} * {multiplier} + {}", numeral(x, b), numeral(c, b)).as_bytes());
        let p = (x % r).checked_mul(m)?;
        let t = p.checked_add(c)?;
        lines.extend([
            state,
            format!("{} * {multiplier} = {}", x % r, numeral(p, b)).into_bytes(),
            format!("{} + {} = {}", numeral(p, b), numeral(c, b), numeral(t, b)).into_bytes(),
        ]);
        if x < r {
            break;
        }
        settled.insert(0, b"0123456789"[(t % r) as usize]);
        (x, c) = (x / r, t / r);
    }
    Some((lines, product))
}

/// [definition; the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] **A sum's or a difference's worked chain**
/// in radix `b` (two to ten), in the product's form: for each place of the longer operand a state `D X + Y + c` (`D X - Y - c`, `minus`,
/// `x ≥ y`), the settled digits, a space and what is left still an expression, the first with ` + 0`; then the head's two plain
/// records and, after the last place, the answer. A sum's records are the head's digits' sum `u + v = s` and the carry's `s + c = t`,
/// the next state carrying `t = b c' + e`. A difference's are what the head takes, `v + c = w`, and the take from the head's digit,
/// `u − w = t` where `u ≥ w`, else from the digit with a place borrowed, `u′ − w = t` with `u′ = u + b` as its numeral and the next carry
/// one. Two operands of one place have no line. `None` where `b` is no radix of two to ten or a difference's first operand is the
/// smaller. Why: the step is the product's (a state, a meeting, a carry) with the multiplier's product replaced by the second strand's
/// digit, so a section of sums and differences trains the moves a binary product's chain asks of its head's sums, and every record it
/// writes is true and never negative. `tools/unfold_world.py` (`worked_sum_chain`) is its reference.
pub fn sum_chain(x: u128, y: u128, minus: bool, b: u8) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
    if !(2..=10).contains(&b) || (minus && x < y) {
        return None;
    }
    let r = u128::from(b);
    let (op, answer) = if minus { ('-', x - y) } else { ('+', x.checked_add(y)?) };
    let answer = numeral(answer, b).into_bytes();
    let mut lines = Vec::new();
    if x < r && y < r {
        return Some((lines, answer));
    }
    let (mut xs, mut ys, mut c, mut settled) = (x, y, 0u128, Vec::<u8>::new());
    loop {
        let mut state = settled.clone();
        if !state.is_empty() {
            state.push(b' ');
        }
        state.extend_from_slice(format!("{} {op} {} {op} {}", numeral(xs, b), numeral(ys, b), numeral(c, b)).as_bytes());
        let (u, v) = (xs % r, ys % r);
        let e;
        if minus {
            let w = v + c;
            let borrow = u128::from(u < w);
            let t = u + borrow * r - w;
            lines.extend([state, format!("{v} + {c} = {}", numeral(w, b)).into_bytes(), format!("{} - {} = {t}", numeral(u + borrow * r, b), numeral(w, b)).into_bytes()]);
            (e, c) = (t, borrow);
        } else {
            let (s, t) = (u + v, u + v + c);
            lines.extend([state, format!("{u} + {v} = {}", numeral(s, b)).into_bytes(), format!("{} + {c} = {}", numeral(s, b), numeral(t, b)).into_bytes()]);
            (e, c) = (t % r, t / r);
        }
        if xs < r && ys < r {
            return Some((lines, answer));
        }
        settled.insert(0, b"0123456789"[e as usize]);
        (xs, ys) = (xs / r, ys / r);
    }
}

const BINARY_DRAW: u64 = 0x6269_6E61_7279_0A05;

/// [definition; the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] **The binary world's draw at `key`**:
/// `(op, x, y)` with `op` one of `*`, `+`, `-` drawn from the key's stream, or `kind`'s where it is given: a product's operand of one to
/// eight places by a multiplier of two or three places, a sum's or a difference's operands of one to eight places each (a difference's
/// first the larger), every numeral in radix two. A draw whose expression is [`held`] (as written) is never written into a section and
/// is drawn again from its stream; with `keep_held` the draw kept is the first that is held. `tools/unfold_world.py` (`binary_draw`) is
/// its reference, draw for draw.
pub fn binary_draw(key: u64, keep_held: bool, kind: Option<u8>) -> (u8, u128, u128) {
    // the key's stream: each draw a step of the mixer, read modulo its count; a width's draw an operand of that many places
    struct Stream(u64);
    impl Stream {
        fn draw(&mut self, n: u64) -> u64 {
            self.0 = mix(self.0);
            self.0 % n
        }
        fn width(&mut self, w: u64) -> u128 {
            let low = if w == 1 { 0 } else { 1u64 << (w - 1) };
            u128::from(low + self.draw((1u64 << w) - low))
        }
    }
    let mut z = Stream(mix(key ^ BINARY_DRAW));
    loop {
        let drawn = b"*+-"[z.draw(3) as usize];
        let op = kind.unwrap_or(drawn);
        let wx = 1 + z.draw(8);
        let x = z.width(wx);
        let wy = if op == b'*' { 2 + z.draw(2) } else { 1 + z.draw(8) };
        let y = z.width(wy);
        let (x, y) = if op == b'-' && x < y { (y, x) } else { (x, y) };
        if held(&binary_expression(op, x, y)) == keep_held {
            return (op, x, y);
        }
    }
}

const BINARY_PICK: u64 = 0x6269_6E61_7279_0A06;

/// [definition; the lead, December 3, the binary diet] **Whether a section's arithmetic record at `key` is the binary world's**: one key
/// in four, by the world's mixer over the key and a salt of its own. Why mixed: a region's kind and the rules and worked worlds' parity
/// are read from the key's own low bits, and a pick by those bits met one kind alone in a terrain whose kinds cycle (a store test's first
/// run: every binary record a difference).
pub fn binary_at(key: u64) -> bool {
    mix(key ^ BINARY_PICK) % 4 == 0
}

/// A binary draw's expression as the world writes it, `X op Y` in radix two.
pub fn binary_expression(op: u8, x: u128, y: u128) -> Vec<u8> {
    format!("{} {} {}", numeral(x, 2), char::from(op), numeral(y, 2)).into_bytes()
}

/// [definition; the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] **The binary world's record at `key`**: the
/// expression `X op Y` (`op` [`binary_draw`]'s, or `kind`'s where given) and what the worked world writes after its `= `: a line feed
/// and each line of its chain ([`chain_product`], [`sum_chain`] in radix two), then a line feed and the answer, or the answer alone
/// where both operands have one place. `keep_held` as in [`binary_draw`]. `tools/unfold_world.py` (`binary_record`) is its reference.
pub fn binary_record(key: u64, keep_held: bool, kind: Option<u8>) -> (Vec<u8>, Vec<u8>) {
    let (op, x, y) = binary_draw(key, keep_held, kind);
    let (lines, answer) = if op == b'*' { chain_product(x, y, 2) } else { sum_chain(x, y, op == b'-', 2) }.unwrap_or_default();
    let mut out = Vec::new();
    for line in &lines {
        out.push(b'\n');
        out.extend_from_slice(line);
    }
    if !lines.is_empty() {
        out.push(b'\n');
    }
    out.extend_from_slice(&answer);
    (binary_expression(op, x, y), out)
}


/// The radix no section of the rules world writes: a panel's chains in it are read under a table she never trained on.
pub const RULES_HELD_RADIX: u8 = 7;
const RULES_OTHERS: u64 = 0x6F74_6865_7273_0A01;
const RULES_ORDER: u64 = 0x6F72_6465_720A_0A02;
const RULES_DRAW: u64 = 0x7275_6C65_730A_0A03;

/// [definition; the formal thread, December 2; the unfolding record §13] **The table that stands above a rules question**: the
/// records the chain of `a * m` in radix `b` will write (each head's product and each sum, once; for an operand of one place the
/// question's own record), among as many records of the same radix whose expressions it will not write (the whole of the rest
/// where the radix holds fewer). The others are the lines of least rank under `key`, and the table's order is its lines' rank under
/// `key` and a second salt, a line's rank the world's mixer over the key and the line's octets. Every line is a true record of the
/// radix and no two share an expression, so each expression the chain writes is answered by one line above it. Why: a rule that
/// stands in the passage is read, and a rule that was memorized is recalled; only the first carries to a radix, an alphabet or a
/// kind of expression no section wrote. Terrain at the exterior; `tools/unfold_world.py` (`rules_menu`) is its reference.
pub fn rules_menu(a: u128, m: u8, b: u8, key: u64) -> Option<Vec<Vec<u8>>> {
    let (lines, answer) = rules_product(a, m, b)?;
    let cut = |line: &[u8]| line.windows(3).position(|w| w == b" = ");
    let mut need: Vec<Vec<u8>> = Vec::new();
    if lines.is_empty() {
        need.push(format!("{} * {m} = {}", numeral(a, b), String::from_utf8_lossy(&answer)).into_bytes());
    }
    for line in lines {
        if cut(&line).is_some() && !need.contains(&line) {
            need.push(line);
        }
    }
    let left = |line: &[u8]| line[..cut(line).unwrap_or(line.len())].to_vec();
    let taken: Vec<Vec<u8>> = need.iter().map(|line| left(line)).collect();
    let r = u128::from(b);
    let mut pool: Vec<Vec<u8>> = Vec::new();
    for x in 0..r {
        for k in 2..r {
            pool.push(format!("{x} * {k} = {}", numeral(x * k, b)).into_bytes());
            for c in 0..r - 1 {
                pool.push(format!("{} + {c} = {}", numeral(x * k, b), numeral(x * k + c, b)).into_bytes());
            }
        }
    }
    pool.sort();
    pool.dedup();
    pool.retain(|line| !taken.contains(&left(line)));
    let rank = |salt: u64, line: &[u8]| mix(key ^ salt ^ fnv(line));
    pool.sort_by(|p, q| (rank(RULES_OTHERS, p), p).cmp(&(rank(RULES_OTHERS, q), q)));
    let others = need.len().min(pool.len());
    let mut menu = need;
    menu.extend(pool.into_iter().take(others));
    menu.sort_by(|p, q| (rank(RULES_ORDER, p), p).cmp(&(rank(RULES_ORDER, q), q)));
    Some(menu)
}

/// [definition; the formal thread, December 2] **The rules world's draw at `key`**: `(a, m, b)`, a radix of 3 to 10, a multiplier
/// of 2 to `b − 1` and an operand of one to five places in that radix. A draw whose radix is [`RULES_HELD_RADIX`] or whose
/// expression is [`held`] (its numerals as written) is never written into a section and is drawn again from its stream; with
/// `keep_held` the draw kept is the first that is held in either way (a panel's).
pub fn rules_draw(key: u64, keep_held: bool) -> (u128, u8, u8) {
    let mut z = mix(key ^ RULES_DRAW);
    loop {
        let mut draw = |n: u64| {
            z = mix(z);
            z % n
        };
        let b = 3 + draw(8) as u8;
        let m = 2 + draw(u64::from(b) - 2) as u8;
        let width = 1 + draw(5) as u32;
        let low = if width == 1 { 0 } else { u64::from(b).pow(width - 1) };
        let a = u128::from(low + draw(u64::from(b).pow(width) - low));
        if (b == RULES_HELD_RADIX || held(format!("{} * {m}", numeral(a, b)).as_bytes())) == keep_held {
            return (a, m, b);
        }
    }
}

/// [definition; the formal thread, December 2] **The rules world's record at `key`**: the passage up to its question's expression
/// (the table, a line a record, then `A * m`), what the worked world writes after the expression's `= ` (the chain and the
/// answer, every numeral in the draw's radix), and the radix, which no line names. `keep_held` as in [`rules_draw`].
pub fn rules_record(key: u64, keep_held: bool) -> (Vec<u8>, Vec<u8>, u8) {
    let (a, m, b) = rules_draw(key, keep_held);
    let mut passage = Vec::new();
    for line in rules_menu(a, m, b, key).unwrap_or_default() {
        passage.extend_from_slice(&line);
        passage.push(b'\n');
    }
    passage.extend_from_slice(format!("{} * {m}", numeral(a, b)).as_bytes());
    let (lines, answered) = rules_product(a, m, b).unwrap_or_default();
    let mut chain = Vec::new();
    for line in &lines {
        chain.push(b'\n');
        chain.extend_from_slice(line);
    }
    if !lines.is_empty() {
        chain.push(b'\n');
    }
    chain.extend_from_slice(&answered);
    (passage, chain, b)
}

/// [definition; the formal thread, December 2] **What the worked world appends after the `= ` of a product**: a line feed and each
/// line of [`worked_product`], then a line feed and the answer, or the answer alone where the operand has one place; `None` where
/// the expression is no `A * m` of a number and one digit as the world writes them. One kind is worked: a sum's and a difference's
/// state lines shorten a place a line while both strands last, and a quotient's step has no plain record in the world yet.
pub fn worked(expression: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(expression).ok()?.trim_matches(' ');
    let words: Vec<&str> = text.split(' ').filter(|w| !w.is_empty()).collect();
    let [a, "*", m] = words.as_slice() else {
        return None;
    };
    let plain = |w: &str| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit()) && (w.len() == 1 || !w.starts_with('0'));
    if !plain(a) || !plain(m) || m.len() != 1 {
        return None;
    }
    let (lines, answered) = worked_product(a.parse().ok()?, m.parse().ok()?)?;
    let mut out = Vec::new();
    for line in &lines {
        out.push(b'\n');
        out.extend_from_slice(line);
    }
    if !lines.is_empty() {
        out.push(b'\n');
    }
    out.extend_from_slice(&answered);
    Some(out)
}

/// [definition; the formal thread, December 2] **The class a worked chain's state line names**, with its multiplier, or `None`
/// where it is no state line: for `D X * m + c`, `(X m + c) 10^|D| + D`, and for `X * m + c`, `X m + c`.
pub fn worked_class(line: &[u8]) -> Option<(u8, u128)> {
    let text = std::str::from_utf8(line).ok()?;
    let (left, c) = text.split_once(" + ")?;
    let (head, m) = left.split_once(" * ")?;
    let (settled, x) = head.split_once(' ').unwrap_or(("", head));
    let digits = |w: &str| !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit());
    if !(digits(x) && digits(m) && digits(c) && (settled.is_empty() || digits(settled))) {
        return None;
    }
    let (x, m, c): (u128, u8, u128) = (x.parse().ok()?, m.parse().ok()?, c.parse().ok()?);
    let place = 10u128.checked_pow(u32::try_from(settled.len()).ok()?)?;
    let low = if settled.is_empty() { 0 } else { settled.parse().ok()? };
    let class = x.checked_mul(u128::from(m))?.checked_add(c)?.checked_mul(place)?.checked_add(low)?;
    Some((m, class))
}

/// [definition; the formal thread, December 2] **The places where a worked chain asks a plain record's answer**: for each line of
/// `text` that holds ` = ` with something after it, the range of what follows (a question whose chain runs below it ends at its
/// `= ` and asks nothing on its own line). A reading that gives her the chain and takes only these places reads her tables apart
/// from every move (the assisted read of the record §11.4).
pub fn worked_asks(text: &[u8]) -> Vec<std::ops::Range<usize>> {
    let (mut out, mut at) = (Vec::new(), 0usize);
    for line in text.split(|&b| b == b'\n') {
        if let Some(k) = line.windows(3).position(|w| w == b" = ").filter(|k| k + 3 < line.len()) {
            out.push(at + k + 3..at + line.len());
        }
        at += line.len() + 1;
    }
    out
}

/// [definition; the formal thread, December 2; the unfolding record §11.9] **The world's step from a worked chain as it stands**:
/// what the worked world appends to `text`, a question `A * m = ` and whatever lines stand under it, or `None` where it reads no
/// chain there or the chain has ended. The world reads only the last state line and the lines below it, as they are written, and
/// never the question above them. After a state `D X * m + c`, the head's product record `x * m = p`, `x` the operand's last
/// digit. After a product record `u * v = w`, the sum record `w + c = t` with the state's carry and `w` as written. After a sum
/// record `u + v = t`, the next state `eD X' * m + c'` with `t = 10 c' + e` as written, or the answer, the number `tD` names,
/// where the operand is spent. Under a question with no line below it, the first state, or the plain answer where the operand has
/// one place. Each piece opens with the line feed that starts its line, so the pieces from a bare question, joined, are
/// [`worked`]'s text; a record that ends at its `= ` is answered on its own line (the piece is the answer alone, the world's
/// answer to the expression as it is written). Why: a chain she writes herself is answered line by line. A state is the chain's
/// blanket: what follows it is fixed by it and by nothing above it, so the world's answer in kind to a line of hers is its step
/// from her own lines, and a line that slipped is told at that line and stepped from, never set back, which keeps each line's
/// difference its own (Lean `Holonics.Unfolding.answered_chain_splits`). Terrain at the exterior, as [`answer`] is;
/// `tools/unfold_world.py` (`worked_next`) is its reference, and the act that draws it is the lead's build.
pub fn worked_next(text: &[u8]) -> Option<Vec<u8>> {
    rules_next(text, 10)
}

/// [definition; the formal thread, December 2; the unfolding record §13] **The world's step from a chain in radix `b`**:
/// [`worked_next`] with every numeral read and written in that radix (two to ten). A symbol that is no digit of the radix reads no
/// chain. The step is the same in every radix; what differs is the answer the radix's table gives each record.
pub fn rules_next(text: &[u8], b: u8) -> Option<Vec<u8>> {
    if !(2..=10).contains(&b) {
        return None;
    }
    let r = u128::from(b);
    let text = std::str::from_utf8(text).ok()?;
    let lines: Vec<&str> = text.split('\n').collect();
    // A state line's fields: its settled digits as written, its operand, its multiplier and its carry.
    let state = |line: &str| -> Option<(String, u128, u128, u128)> {
        let (left, c) = line.split_once(" + ")?;
        let (head, m) = left.split_once(" * ")?;
        let (settled, x) = head.split_once(' ').unwrap_or(("", head));
        if !settled.is_empty() {
            numeral_value(settled, b)?;
        }
        Some((settled.to_string(), numeral_value(x, b)?, numeral_value(m, b)?, numeral_value(c, b)?))
    };
    // A plain record's fields where the line is `u OP v = w` of digit words; `w` is `None` where nothing follows its `= `.
    let record = |line: &str, op: &str| -> Option<(u128, u128, Option<u128>)> {
        let (left, w) = line.split_once(" = ")?;
        let words: Vec<&str> = left.split(' ').collect();
        let [u, o, v] = words.as_slice() else {
            return None;
        };
        if *o != op {
            return None;
        }
        Some((numeral_value(u, b)?, numeral_value(v, b)?, if w.is_empty() { None } else { Some(numeral_value(w, b)?) }))
    };
    let Some(last) = lines.iter().rposition(|l| state(l).is_some()) else {
        let [q] = lines.as_slice() else {
            return None;
        };
        let (a, m, None) = record(q, "*")? else {
            return None;
        };
        if m >= r || format!("{} * {} = ", numeral(a, b), numeral(m, b)) != *q {
            return None;
        }
        return Some(if a < r { numeral(a.checked_mul(m)?, b) } else { format!("\n{} * {m} + 0", numeral(a, b)) }.into_bytes());
    };
    let (settled, x, m, c) = state(lines[last])?;
    let tail = &lines[last + 1..];
    let Some(first) = tail.first() else {
        return Some(format!("\n{} * {} = {}", x % r, numeral(m, b), numeral((x % r).checked_mul(m)?, b)).into_bytes());
    };
    let (u, v, w) = record(first, "*")?;
    if tail.len() == 1 {
        return Some(match w {
            None => numeral(u.checked_mul(v)?, b),
            Some(w) => format!("\n{} + {} = {}", numeral(w, b), numeral(c, b), numeral(w.checked_add(c)?, b)),
        }
        .into_bytes());
    }
    let (u, v, t) = record(tail[1], "+")?;
    if w.is_none() || tail.len() > 2 {
        return None;
    }
    let Some(t) = t else {
        return Some(numeral(u.checked_add(v)?, b).into_bytes());
    };
    if x < r {
        let place = r.checked_pow(u32::try_from(settled.len()).ok()?)?;
        let low = if settled.is_empty() { 0 } else { numeral_value(&settled, b)? };
        return Some(format!("\n{}", numeral(t.checked_mul(place)?.checked_add(low)?, b)).into_bytes());
    }
    Some(format!("\n{}{settled} {} * {} + {}", t % r, numeral(x / r, b), numeral(m, b), numeral(t / r, b)).into_bytes())
}

/// The signs a table world's table stands under: names alone, each meaning what its table says.
const TABLE_SIGNS: &[u8] = b"*+&|";
const TABLE_DRAW: u64 = 0x7461_626C_650A_0A05;
const TABLE_ORDER: u64 = 0x7461_626C_650A_0A06;
const TABLE_HELD: u64 = 0x7461_626C_650A_0A07;

/// An expression of the table world: a value, one letter, or two expressions under a sign. The left side of a sign is written
/// bare and the right side in spaced parentheses where it is itself an expression, so `a * b * c` is `(a * b) * c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableTree {
    Value(u8),
    Meet(Box<TableTree>, u8, Box<TableTree>),
}

/// The six letters no section of the table world writes: the letters of least rank under the world's mixer and a salt, in order.
pub fn table_held_letters() -> [u8; 6] {
    let mut letters: Vec<u8> = (b'a'..=b'z').collect();
    letters.sort_by_key(|&c| mix(TABLE_HELD ^ u64::from(c)));
    let mut held = [0u8; 6];
    held.copy_from_slice(&letters[..6]);
    held.sort_unstable();
    held
}

fn table_show(e: &TableTree, out: &mut Vec<u8>) {
    match e {
        TableTree::Value(v) => out.push(*v),
        TableTree::Meet(l, s, r) => {
            table_show(l, out);
            out.extend_from_slice(&[b' ', *s, b' ']);
            if let TableTree::Value(v) = **r {
                out.push(v);
            } else {
                out.extend_from_slice(b"( ");
                table_show(r, out);
                out.extend_from_slice(b" )");
            }
        }
    }
}

/// The tree of an expression as the table world writes it, or `None` where the text is none.
fn table_read(text: &str) -> Option<TableTree> {
    fn value(t: &str) -> Option<u8> {
        match t.as_bytes() {
            [c] if c.is_ascii_lowercase() => Some(*c),
            _ => None,
        }
    }
    fn expression(tokens: &[&str], at: &mut usize) -> Option<TableTree> {
        let mut e = TableTree::Value(value(tokens.get(*at)?)?);
        *at += 1;
        while *at + 1 < tokens.len() {
            let [s] = tokens[*at].as_bytes() else { break };
            if !TABLE_SIGNS.contains(s) {
                break;
            }
            *at += 1;
            let r = if tokens[*at] == "(" {
                *at += 1;
                let r = expression(tokens, at)?;
                if matches!(r, TableTree::Value(_)) || tokens.get(*at) != Some(&")") {
                    return None;
                }
                *at += 1;
                r
            } else {
                let r = TableTree::Value(value(tokens[*at])?);
                *at += 1;
                r
            };
            e = TableTree::Meet(Box::new(e), *s, Box::new(r));
        }
        Some(e)
    }
    let tokens: Vec<&str> = text.split(' ').collect();
    let mut at = 0;
    let e = expression(&tokens, &mut at)?;
    (at == tokens.len()).then_some(e)
}

fn table_leaves(e: &TableTree) -> usize {
    match e {
        TableTree::Value(_) => 1,
        TableTree::Meet(l, _, r) => table_leaves(l) + table_leaves(r),
    }
}

/// The first meeting of an expression of two values or more, `(x, sign, y)`: the first place from the left where two values
/// stand with one sign between them.
fn table_meeting(e: &TableTree) -> Option<(u8, u8, u8)> {
    let TableTree::Meet(l, s, r) = e else {
        return None;
    };
    match (&**l, &**r) {
        (TableTree::Value(x), TableTree::Value(y)) => Some((*x, *s, *y)),
        (TableTree::Value(_), r) => table_meeting(r),
        (l, _) => table_meeting(l),
    }
}

/// The expression with its first meeting replaced by the value `v`.
fn table_put(e: &TableTree, v: u8) -> TableTree {
    let TableTree::Meet(l, s, r) = e else {
        return e.clone();
    };
    match (&**l, &**r) {
        (TableTree::Value(_), TableTree::Value(_)) => TableTree::Value(v),
        (TableTree::Value(_), r) => TableTree::Meet(l.clone(), *s, Box::new(table_put(r, v))),
        (l, _) => TableTree::Meet(Box::new(table_put(l, v)), *s, r.clone()),
    }
}

fn table_roll(z: &mut u64, n: usize) -> usize {
    *z = mix(*z);
    (*z % n as u64) as usize
}

fn table_pick(z: &mut u64, pool: &[u8], n: usize) -> Vec<u8> {
    let mut pool = pool.to_vec();
    for i in 0..n {
        let j = i + table_roll(z, pool.len() - i);
        pool.swap(i, j);
    }
    pool.truncate(n);
    pool
}

fn table_tree(z: &mut u64, k: usize, word: bool, names: &[u8], signs: &[u8]) -> TableTree {
    if k == 1 {
        return TableTree::Value(names[table_roll(z, names.len())]);
    }
    let cut = if word { k - 1 } else { 1 + table_roll(z, k - 1) };
    let left = table_tree(z, cut, word, names, signs);
    let s = signs[table_roll(z, signs.len())];
    let right = table_tree(z, k - table_leaves(&left), word, names, signs);
    TableTree::Meet(Box::new(left), s, Box::new(right))
}

/// What the table world writes after an expression's `= ` under a table: while more than two values stand, a line feed and the
/// first meeting's record, a line feed and the expression with the meeting replaced by its value, as a question; then the last
/// question's answer on its own line.
fn table_chain(e: &TableTree, table: &std::collections::BTreeMap<(u8, u8, u8), u8>) -> Option<Vec<u8>> {
    let (mut e, mut out) = (e.clone(), Vec::new());
    while table_leaves(&e) > 2 {
        let (x, s, y) = table_meeting(&e)?;
        let v = *table.get(&(x, s, y))?;
        out.extend_from_slice(&[b'\n', x, b' ', s, b' ', y, b' ', b'=', b' ', v, b'\n']);
        e = table_put(&e, v);
        table_show(&e, &mut out);
        out.extend_from_slice(b" = ");
    }
    out.push(*table.get(&table_meeting(&e)?)?);
    Some(out)
}

/// [definition; the formal thread, December 3, Brandon's lenses of December 2, 22:14 and 23:00 UTC; the record of December 3]
/// **The table world's record at `key`**: the passage up to its last question's expression, and what the world writes after
/// that expression's `= `. The passage is a table and one to three expressions under it. The values are two to four letters
/// named afresh at every key; one or two signs of `* + & |`, each with a whole table over the values, a line a meeting
/// (`x sign y = v`), half the draws drawn entry by entry and half a ring under the names drawn; the lines stand in the order of
/// their rank under `key`. An expression holds two to six values, half the draws a word (`a * b * c`) and half split at a drawn
/// place at every level, a right side that is itself an expression in spaced parentheses. Each expression but the last stands
/// with its whole record. A record is the question `E = ` and, while more than two values stand, the first meeting (the first
/// place two values stand with one sign between them) as a plain record with the table's value, then the expression with that
/// meeting replaced by the value, as a question; a question of two values is answered on its own line. So what follows any
/// question is that question's own record. A draw whose passage is [`held`] is never written into a section and is drawn
/// again from its stream; with `keep_held` the draw kept is the first that is held. No section writes a letter of
/// [`table_held_letters`] (a panel's records in them are the tool's).
///
/// Why: the rules world ([`rules_record`]) reads its rules from the passage and still writes arithmetic, where her stores of
/// base ten answer beside the table (at the rules arm's 600 sections a held ask whose table's answer is not base ten's was
/// answered by the table at 141 of 245 and by base ten at 23 with the reader's key, at 70 and 37 without it; the unfolding
/// receipts, V1). Here no answer stands anywhere but in the table above: the names are drawn again at every key, so
/// a record's value is read or it is not had. A word under a table is a machine of finitely many states run on its input, a
/// product's head among them, and under a ring a walk; a nested expression takes its operands before its operation, as a
/// program's evaluation does; and a table of two values is a connective's truth table. The step is the same under every
/// table, as it was in every radix. Terrain at the exterior, as [`answer`] is; `tools/unfold_world.py` (`table_record`,
/// `table_sources`) is its reference, and the terrain's word that draws it is `tables`
/// ([`holonics_engine::field::PassTerrain::tables`], the region builder of `crate::store::terrain_section`).
pub fn table_record(key: u64, keep_held: bool) -> (Vec<u8>, Vec<u8>) {
    let held_letters = table_held_letters();
    let letters: Vec<u8> = (b'a'..=b'z').filter(|c| !held_letters.contains(c)).collect();
    let mut z = mix(key ^ TABLE_DRAW);
    loop {
        let (n, count, asked) = (2 + table_roll(&mut z, 3), 1 + table_roll(&mut z, 2), 1 + table_roll(&mut z, 3));
        let names = table_pick(&mut z, &letters, n);
        let signs = table_pick(&mut z, TABLE_SIGNS, count);
        let mut table = std::collections::BTreeMap::new();
        for &s in &signs {
            let cycle = table_roll(&mut z, 2) == 1;
            for x in 0..n {
                for y in 0..n {
                    let v = if cycle { (x + y) % n } else { table_roll(&mut z, n) };
                    table.insert((names[x], s, names[y]), names[v]);
                }
            }
        }
        let mut expressions = Vec::new();
        for _ in 0..asked {
            let leaves = 2 + table_roll(&mut z, 5);
            let word = table_roll(&mut z, 2) == 0;
            expressions.push(table_tree(&mut z, leaves, word, &names, &signs));
        }
        let mut menu: Vec<Vec<u8>> = table.iter().map(|(&(x, s, y), &v)| vec![x, b' ', s, b' ', y, b' ', b'=', b' ', v]).collect();
        menu.sort_by_key(|line| (mix(key ^ TABLE_ORDER ^ fnv(line)), line.clone()));
        let mut passage = Vec::new();
        for line in &menu {
            passage.extend_from_slice(line);
            passage.push(b'\n');
        }
        let (last, earlier) = expressions.split_last().expect("one expression at least");
        for e in earlier {
            table_show(e, &mut passage);
            passage.extend_from_slice(b" = ");
            passage.extend_from_slice(&table_chain(e, &table).expect("a whole table answers every meeting"));
            passage.push(b'\n');
        }
        table_show(last, &mut passage);
        if held(&passage) == keep_held {
            return (passage, table_chain(last, &table).expect("a whole table answers every meeting"));
        }
    }
}

/// A plain record's fields `(x, sign, y, v)` where the line is `x sign y = v` of values, `v` `None` where nothing follows its
/// `= `, or `None` where it is no such line.
fn table_line(line: &str) -> Option<(u8, u8, u8, Option<u8>)> {
    let (left, v) = line.split_once(" = ")?;
    let e = table_read(left)?;
    let (x, s, y) = table_meeting(&e).filter(|_| table_leaves(&e) == 2)?;
    match v.as_bytes() {
        [] => Some((x, s, y, None)),
        [v] if v.is_ascii_lowercase() => Some((x, s, y, Some(*v))),
        _ => None,
    }
}

/// [definition; the formal thread, December 3; the record of December 3] **The world's step from a table record as it stands**:
/// what the table world appends to `text`, or `None` where it reads no chain there or the chain has ended. The table is the
/// passage's own: the answered records that open `text`, a line each, down to the first line that is none (the first to give a
/// meeting holds where two disagree). The world then reads the last line and, under an answered record, the question above it,
/// as they are written. A question of two values that ends at its `= `, or a record that does, is answered by the table (the
/// piece is the answer alone). A question of more gets a line feed and its first meeting's record. An answered record under a
/// question of more than two values gets a line feed and that question with its first meeting replaced by the record's answer
/// as written, as a question. The pieces from a bare question, joined, are [`table_record`]'s text. Why nothing is handed to
/// the step but the text: the rules it steps by are the lines she was given, so the world answers her in kind from what she
/// read and what she wrote, and a line of hers that differs is stepped from as written ([`worked_next`]).
pub fn table_next(text: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(text).ok()?;
    let lines: Vec<&str> = text.split('\n').collect();
    let mut table = std::collections::BTreeMap::new();
    let mut k = 0;
    while let Some((x, s, y, Some(v))) = lines.get(k).and_then(|line| table_line(line)) {
        table.entry((x, s, y)).or_insert(v);
        k += 1;
    }
    let chain = &lines[k..];
    let last = chain.last()?;
    let question = |line: &str| line.strip_suffix(" = ").and_then(table_read);
    if let Some(e @ TableTree::Meet(..)) = question(last) {
        let (x, s, y) = table_meeting(&e)?;
        let v = *table.get(&(x, s, y))?;
        return Some(if table_leaves(&e) == 2 { vec![v] } else { vec![b'\n', x, b' ', s, b' ', y, b' ', b'=', b' ', v] });
    }
    let (_, _, _, Some(v)) = table_line(last)? else {
        return None;
    };
    let above = question(chain.get(chain.len().checked_sub(2)?)?)?;
    if table_leaves(&above) < 3 {
        return None;
    }
    let mut out = vec![b'\n'];
    table_show(&table_put(&above, v), &mut out);
    out.extend_from_slice(b" = ");
    Some(out)
}

/// The value of an expression as the world writes it, or `None` where the world does not read it.
pub fn value(text: &[u8]) -> Option<i128> {
    let mut at = 0usize;
    let v = sum(text, &mut at)?;
    skip(text, &mut at);
    if at == text.len() { Some(v) } else { None }
}

fn skip(t: &[u8], at: &mut usize) {
    while *at < t.len() && t[*at] == b' ' {
        *at += 1;
    }
}

fn sum(t: &[u8], at: &mut usize) -> Option<i128> {
    let mut v = product(t, at)?;
    loop {
        skip(t, at);
        match t.get(*at) {
            Some(b'+') => {
                *at += 1;
                v = v.checked_add(product(t, at)?)?;
            }
            Some(b'-') => {
                *at += 1;
                v = v.checked_sub(product(t, at)?)?;
            }
            _ => return Some(v),
        }
    }
}

fn product(t: &[u8], at: &mut usize) -> Option<i128> {
    let mut v = atom(t, at)?;
    loop {
        skip(t, at);
        if t.get(*at) == Some(&b'*') {
            *at += 1;
            v = v.checked_mul(atom(t, at)?)?;
        } else {
            return Some(v);
        }
    }
}

fn atom(t: &[u8], at: &mut usize) -> Option<i128> {
    skip(t, at);
    match t.get(*at) {
        Some(b'(') => {
            *at += 1;
            let v = sum(t, at)?;
            skip(t, at);
            if t.get(*at) != Some(&b')') {
                return None;
            }
            *at += 1;
            Some(v)
        }
        Some(d) if d.is_ascii_digit() => {
            let from = *at;
            while *at < t.len() && t[*at].is_ascii_digit() {
                *at += 1;
            }
            let digits = &t[from..*at];
            if digits.len() > 1 && digits[0] == b'0' {
                return None;
            }
            let mut v: i128 = 0;
            for &d in digits {
                v = v.checked_mul(10)?.checked_add(i128::from(d - b'0'))?;
            }
            Some(v)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [definition; Build B] The world reads its own records as `tools/arithmetic_world.py` writes them, and answers only the act.
    #[test]
    fn the_world_reads_its_own_records_and_answers_the_act() {
        assert_eq!(value(b"619136 + 272568"), Some(891_704));
        assert_eq!(value(b"(5 * 34) * 1279"), Some(217_430));
        assert_eq!(value(b"4379 * (3 - 627)"), Some(-2_732_496));
        assert_eq!(value(b"0 + ((7113 - 8) - 9)"), Some(7096));
        assert_eq!(value(b"2 + 3 * 4"), Some(14), "a product binds first");
        assert_eq!(value(b"10 - 3 - 2"), Some(5), "left to right");
        for bad in [&b"007 + 1"[..], b"1 +", b"(1 + 2", b"1 + 2)", b"plus", b"", b"1 2", b"99999999999999999999 * 99999999999999999999 * 99999"] {
            assert_eq!(value(bad), None, "{}", String::from_utf8_lossy(bad));
        }
        assert_eq!(react(b"5125 - 73 = 1\n8 + "), Reaction { read: 12, appended: b"5052\n".to_vec() });
        assert_eq!(react(b"5125 -- 73 = 1"), Reaction { read: 13, appended: b"?\n".to_vec() });
        assert_eq!(react(b"cat\n8 = 1"), Reaction { read: 4, appended: b"?\n".to_vec() });
        assert_eq!(react(b"no end"), Reaction { read: 6, appended: b"\n?\n".to_vec() });
    }

    /// [definition; the formal thread, December 2] The unfolded world writes a product as the chain of its states and a quotient as
    /// the same states upward: every line names the question's class and has one length, the two numbers stand where they stood one
    /// line back, each line's two results are the two results of one division of symbols on the line above, a chain of one step is
    /// the plain record, and the last line is the world's own answer, at the widths the cross world writes, the width it holds and
    /// two it never draws.
    #[test]
    fn the_unfolded_world_writes_a_product_as_the_chain_of_its_steps() {
        assert_eq!(unfolded(b"8393 * 3").unwrap(), b"\n839 * 3 + 0 9\n83 * 3 + 2 79\n8 * 3 + 1 179\n25179".to_vec());
        assert_eq!(unfolded(b"25179 / 3").unwrap(), b"\n0 * 3 + 2 5179\n08 * 3 + 1 179\n083 * 3 + 2 79\n0839 * 3 + 0 9\n8393 r 0".to_vec());
        assert_eq!(unfolded(b"25180 / 3").unwrap().split(|&b| b == b'\n').next_back(), Some(&b"8393 r 1"[..]));
        assert_eq!(unfolded(b"7 * 3").unwrap(), b"21".to_vec());
        assert_eq!(unfolded(b"7 / 3").unwrap(), b"2 r 1".to_vec());
        assert_eq!(unfolded(b"0 * 0").unwrap(), b"0".to_vec());
        for other in [&b"12 * 34"[..], b"3 - 12", b"copy 1 2", b"007 * 3", b"7 * 03", b"", b"7 *", b"7 / 0", b"12 / 34", b"012 + 3", b"1 + 2 + 3"] {
            assert_eq!(unfolded(other), None, "{}", String::from_utf8_lossy(other));
        }
        assert_eq!(unfolded_class(b"83 * 3 + 2 79"), Some((3, 25_179)));
        assert_eq!(unfolded_class(b"83 * 3 + 1 79"), Some((3, 25_079)), "a carry one low names another class");
        assert_eq!(unfolded_class(b"083 * 3 + 2 79"), Some((3, 25_179)), "a quotient's word keeps its leading zero");
        assert_eq!(unfolded_class(b"83 * 3 + 279"), None);
        assert_eq!(unfolded_class(b"83 * 3 = 2 79"), None);
        let digit = |b: u8| u128::from(b - b'0');
        let mut z = 0x756e_666f_6c64u64;
        for n in 0..4_000u32 {
            let mut draw = |of: u64| {
                z = mix(z);
                z % of
            };
            let width = 1 + n % 7;
            let low = if width == 1 { 0 } else { 10u64.pow(width - 1) };
            let (a, m) = (u128::from(low + draw(10u64.pow(width) - low)), draw(10) as u8);
            let expression = format!("{a} * {m}").into_bytes();
            let (lines, answered) = unfolded_product(a, m).unwrap();
            assert_eq!(Some(answered.clone()), answer(&expression), "{a} * {m}");
            assert_eq!(lines.len(), width as usize - 1, "one state a place of the operand after the first");
            assert!(lines.iter().all(|l| l.len() == lines[0].len() && unfolded_class(l) == Some((m, a * u128::from(m)))), "{a} * {m}");
            let question = format!("{a} * {m} + 0 ").into_bytes();
            for (k, (above, line)) in std::iter::once(&question).chain(&lines).zip(&lines).enumerate() {
                let kept = width as usize - 1 - k;
                assert_eq!(line[..kept], above[..kept], "the operand stands where it stood");
                assert_eq!(line[line.len() - k..], above[above.len() - k..], "the settled digits stand where they stood");
                let t = digit(above[kept]) * u128::from(m) + digit(above[kept + 8]);
                assert_eq!((t / 10, t % 10), (digit(line[kept + 7]), digit(line[kept + 9])), "the head's step at {a} * {m}");
            }
            let mut whole = Vec::new();
            for line in lines.iter().chain(std::iter::once(&answered)) {
                whole.extend_from_slice(if lines.is_empty() { b"" } else { b"\n" });
                whole.extend_from_slice(line);
            }
            assert_eq!(unfolded(&expression).unwrap(), whole);

            // The quotient of the product with a remainder carried in writes the same states upward.
            if m == 0 {
                assert_eq!(unfolded_quotient(a, m), None);
                continue;
            }
            let dividend = a * u128::from(m) + u128::from(draw(u64::from(m)));
            let rest = dividend.to_string().into_bytes();
            let (up, answered) = unfolded_quotient(dividend, m).unwrap();
            assert_eq!(answered, format!("{} r {}", dividend / u128::from(m), dividend % u128::from(m)).into_bytes());
            assert_eq!(up.len(), rest.len() - 1, "one state a place of the dividend after the first");
            assert!(up.iter().all(|l| l.len() == up[0].len() && unfolded_class(l) == Some((m, dividend))), "{dividend} / {m}");
            let mut question = format!(" * {m} + 0 ").into_bytes();
            question.extend_from_slice(&rest);
            for (k, (above, line)) in std::iter::once(&question).chain(&up).zip(&up).enumerate() {
                assert_eq!(line[..k], above[..k], "the quotient's digits stand where they stood");
                assert_eq!(line[line.len() - (rest.len() - 1 - k)..], above[above.len() - (rest.len() - 1 - k)..], "the rest stands where it stood");
                let t = 10 * digit(above[k + 7]) + digit(above[k + 9]);
                assert_eq!((t / u128::from(m), t % u128::from(m)), (digit(line[k]), digit(line[k + 8])), "the head's step at {dividend} / {m}");
                assert_eq!(digit(above[k + 3]), u128::from(m));
            }
            let down = unfolded_product(dividend / u128::from(m), m).unwrap().0;
            let stripped: Vec<Vec<u8>> = up.iter().rev().map(|l| l[l.iter().position(|&b| b != b'0').unwrap()..].to_vec()).collect();
            if dividend % u128::from(m) == 0 {
                assert_eq!(stripped[..down.len()], down[..], "past its zeros a quotient's lines are its product's, upward");
            }
        }
    }

    /// [definition; the formal thread, December 2; the unfolding record §6] A sum and a difference unfold as two strands under one
    /// head: every line names the value, each line's two computed symbols are one division with remainder of the three edge symbols
    /// of the line above, a spent strand stands as zero, two operands of one place write the plain record, and the last line is the
    /// world's own answer, at the widths the world draws and four it never does.
    #[test]
    fn the_unfolded_world_writes_a_sum_and_a_difference_as_two_strands_under_one_head() {
        assert_eq!(unfolded(b"774 + 399").unwrap(), b"\n77 + 39 + 1 3\n7 + 3 + 1 73\n1173".to_vec());
        assert_eq!(unfolded(b"774 - 399").unwrap(), b"\n77 - 39 - 1 5\n7 - 3 - 1 75\n375".to_vec());
        assert_eq!(unfolded(b"1234 + 56").unwrap(), b"\n123 + 5 + 1 0\n12 + 0 + 0 90\n1 + 0 + 0 290\n1290".to_vec());
        assert_eq!(unfolded(b"100 - 99").unwrap(), b"\n10 - 9 - 1 1\n1 - 0 - 1 01\n1".to_vec());
        assert_eq!(unfolded(b"7 + 8").unwrap(), b"15".to_vec());
        assert_eq!(unfolded(b"8 - 8").unwrap(), b"0".to_vec());
        assert_eq!(unfolded_value(b"77 + 39 + 1 3"), Some(1_173));
        assert_eq!(unfolded_value(b"77 + 39 + 0 3"), Some(1_163), "a carry dropped names another value");
        assert_eq!(unfolded_value(b"7 - 3 - 1 75"), Some(375));
        assert_eq!(unfolded_value(b"83 * 3 + 2 79"), Some(25_179));
        assert_eq!(unfolded_value(b"7 + 3 - 1 75"), None, "one operator a line");
        assert_eq!(unfolded_value(b"7 - 9 - 1 75"), None, "a difference's leading part never falls under zero");
        assert_eq!(unfolded_value(b"1173"), None);
        let mut z = 0x7374_7261_6e64_73u64;
        for n in 0..4_000u32 {
            let mut draw = |of: u64| {
                z = mix(z);
                z % of
            };
            let mut number = |width: u32| {
                let low = if width == 1 { 0 } else { 10u64.pow(width - 1) };
                u128::from(low + draw(10u64.pow(width) - low))
            };
            let (p, q) = (number(1 + n % 7), number(1 + (n / 7) % 7));
            for minus in [false, true] {
                let (x, y) = if minus { (p.max(q), p.min(q)) } else { (p, q) };
                let op = if minus { '-' } else { '+' };
                let value = if minus { x - y } else { x + y };
                let expression = format!("{x} {op} {y}").into_bytes();
                let (lines, answered) = unfolded_strands(x, y, minus).unwrap();
                assert_eq!(Some(answered.clone()), answer(&expression), "{x} {op} {y}");
                assert_eq!(lines.len(), x.to_string().len().max(y.to_string().len()) - 1, "one state a place of the longer operand after the first");
                assert!(lines.iter().all(|l| unfolded_value(l) == Some(value)), "{x} {op} {y}");
                let question = format!("{x} {op} {y} {op} 0 ").into_bytes();
                for (above, line) in std::iter::once(&question).chain(&lines).zip(&lines) {
                    let words = |l: &[u8]| String::from_utf8_lossy(l).split(' ').map(str::to_owned).collect::<Vec<_>>();
                    let (wa, w) = (words(above), words(line));
                    let edge = |word: &str| u128::from(word.as_bytes()[word.len() - 1] - b'0');
                    let (a, b, c): (u128, u128, u128) = (edge(&wa[0]), edge(&wa[2]), wa[4].parse().unwrap());
                    let (carry, e): (u128, u128) = (w[4].parse().unwrap(), u128::from(w[5].as_bytes()[0] - b'0'));
                    if minus {
                        assert_eq!(a + 10 * carry, b + c + e, "the head's step at {x} - {y}");
                    } else {
                        assert_eq!(a + b + c, 10 * carry + e, "the head's step at {x} + {y}");
                    }
                    assert!(carry <= 1 && w[5][1..] == wa[5], "the settled digits stand behind the new one");
                    let rest = |word: &str| if word.len() == 1 { "0".to_owned() } else { word[..word.len() - 1].to_owned() };
                    assert_eq!((w[0].clone(), w[2].clone()), (rest(&wa[0]), rest(&wa[2])), "each strand loses its edge, and a spent strand stands as zero");
                }
                let mut whole = Vec::new();
                for line in lines.iter().chain(std::iter::once(&answered)) {
                    whole.extend_from_slice(if lines.is_empty() { b"" } else { b"\n" });
                    whole.extend_from_slice(line);
                }
                assert_eq!(unfolded(&expression).unwrap(), whole);
            }
        }
    }

    /// [definition; the formal thread, December 2] The worked world writes a product's every step as a state and two plain records
    /// that the world itself answers: every state names the product, each record is the world's own answer to its own question,
    /// the head's operands stand ten places before the product record's at every width and every step, the carry 16 or 18 places
    /// before the sum record's, and the sum's last digit two places before the next state's first.
    #[test]
    fn the_worked_world_writes_each_step_as_two_plain_records() {
        assert_eq!(
            worked(b"7583 * 5").unwrap(),
            b"\n7583 * 5 + 0\n3 * 5 = 15\n15 + 0 = 15\n5 758 * 5 + 1\n8 * 5 = 40\n40 + 1 = 41\n15 75 * 5 + 4\n5 * 5 = 25\n25 + 4 = 29\n915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37\n37915"
                .to_vec()
        );
        assert_eq!(worked(b"7 * 5").unwrap(), b"35".to_vec());
        assert_eq!(worked(b"10 * 0").unwrap(), b"\n10 * 0 + 0\n0 * 0 = 0\n0 + 0 = 0\n0 1 * 0 + 0\n1 * 0 = 0\n0 + 0 = 0\n0".to_vec());
        for other in [&b"7583 + 5"[..], b"7583 * 12", b"07 * 5", b"7583 / 5", b"x * 5"] {
            assert_eq!(worked(other), None, "{}", String::from_utf8_lossy(other));
        }
        assert_eq!(worked_class(b"15 75 * 5 + 4"), Some((5, 37_915)));
        assert_eq!(worked_class(b"7583 * 5 + 0"), Some((5, 37_915)));
        assert_eq!(worked_class(b"15 75 * 5 + 3"), Some((5, 37_815)), "a carry one low names another class");
        assert_eq!(worked_class(b"5 * 5 = 25"), None);
        assert_eq!(worked_class(b"1 5 75 * 5 + 4"), None);
        for n in 0..600u64 {
            let draw = mix(n ^ 0x0077_6F72_6B65_6421);
            let width = 1 + (n % 8) as u32;
            let low = if width == 1 { 0 } else { 10u128.pow(width - 1) };
            let a = low + u128::from(draw) % (10u128.pow(width) - low);
            let m = (mix(draw) % 10) as u8;
            let expression = format!("{a} * {m}").into_bytes();
            let (lines, answered) = worked_product(a, m).unwrap();
            assert_eq!(Some(answered.clone()), answer(&expression), "{a} * {m}");
            assert_eq!(lines.len(), if width == 1 { 0 } else { 3 * width as usize }, "three lines a place of the operand");
            let mut text = format!("{a} * {m} = ").into_bytes();
            let mut at = text.len() + 1;
            text.extend_from_slice(&worked(&expression).unwrap());
            let mut asked = Vec::new();
            for (k, line) in lines.iter().enumerate() {
                assert_eq!(&text[at..at + line.len()], &line[..]);
                if k % 3 == 0 {
                    assert_eq!(worked_class(line), Some((m, a * u128::from(m))), "{a} * {m}: every state names the product");
                    assert!(k == 0 || line[0] == text[at - 2], "{a} * {m}: the new settled digit is the sum's last, two places back");
                } else {
                    let cut = line.windows(3).position(|w| w == b" = ").unwrap();
                    assert_eq!(answer(&line[..cut]), Some(line[cut + 3..].to_vec()), "{a} * {m}: a record is the world's own");
                    asked.push(at + cut + 3..at + line.len());
                    if k % 3 == 1 {
                        assert_eq!(&line[..5], &text[at - 10..at - 5], "{a} * {m}: the head's operands stand ten places back");
                    } else {
                        let p = line.iter().position(|&b| b == b' ').unwrap();
                        assert_eq!(&line[..p], &text[at - 1 - p..at - 1], "{a} * {m}: the product stands on the line above");
                        let back = at + p - (14 + 2 * p);
                        assert_eq!(&line[p..p + 4], &text[back..back + 4], "{a} * {m}: the carry stands 16 or 18 places back");
                    }
                }
                at += line.len() + 1;
            }
            if lines.is_empty() {
                asked.push(at - 1..text.len());
            }
            assert_eq!(worked_asks(&text), asked, "{a} * {m}: the records' answers, and a one-place operand's plain answer");
        }
    }

    /// [definition; the formal thread, December 2; the unfolding record §11.9] The world's step from a chain as it stands: from a bare
    /// question its pieces are the worked text, a record's answer on its own line; it steps from her lines as written, a slipped
    /// carry stepped from and never set back; it reads the last state and the lines below it and nothing above; and it reads no
    /// chain where a line is none of its kinds, and none past the answer.
    #[test]
    fn the_worked_world_steps_from_a_chain_as_it_stands() {
        for n in 0..600u64 {
            let draw = mix(n ^ 0x0061_6E73_7765_7221);
            let width = 1 + (n % 8) as u32;
            let low = if width == 1 { 0 } else { 10u128.pow(width - 1) };
            let a = low + u128::from(draw) % (10u128.pow(width) - low);
            let m = (mix(draw) % 10) as u8;
            let question = format!("{a} * {m} = ").into_bytes();
            let mut whole = question.clone();
            whole.extend_from_slice(&worked(format!("{a} * {m}").as_bytes()).unwrap());
            let mut text = question.clone();
            while let Some(piece) = worked_next(&text) {
                text.extend_from_slice(&piece);
            }
            assert_eq!(text, whole, "{a} * {m}: the pieces from the bare question are the worked text");
            let lines: Vec<&[u8]> = whole.split(|&b| b == b'\n').collect();
            for k in 1..lines.len() {
                let above = lines[..k].join(&b'\n');
                let mut next = vec![b'\n'];
                next.extend_from_slice(lines[k]);
                assert_eq!(worked_next(&above), Some(next.clone()), "{a} * {m}: line {k}");
                if let Some(cut) = lines[k].windows(3).position(|w| w == b" = ") {
                    let mut open = above.clone();
                    open.push(b'\n');
                    open.extend_from_slice(&lines[k][..cut + 3]);
                    assert_eq!(worked_next(&open), Some(lines[k][cut + 3..].to_vec()), "{a} * {m}: line {k}'s answer on its own line");
                }
                let last = (0..k).rev().find(|&j| j == 0 || worked_class(lines[j]).is_some()).unwrap();
                if last > 0 {
                    assert_eq!(worked_next(&lines[last..k].join(&b'\n')), Some(next), "{a} * {m}: line {k} reads nothing above its state");
                }
            }
        }
        assert_eq!(worked_next(b"7583 * 5 = \n7583 * 5 + 0\n3 * 5 = 15\n15 + 0 = 15\n5 758 * 5 + 2"), Some(b"\n8 * 5 = 40".to_vec()));
        assert_eq!(worked_next(b"5 758 * 5 + 2\n8 * 5 = 30"), Some(b"\n30 + 2 = 32".to_vec()), "a record's answer is read as written");
        assert_eq!(worked_next(b"5 758 * 5 + 2\n8 * 5 = 30\n30 + 2 = 32"), Some(b"\n25 75 * 5 + 3".to_vec()));
        assert_eq!(worked_next(b"915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37"), Some(b"\n37915".to_vec()));
        assert_eq!(worked_next(b"0 1 * 0 + 0\n1 * 0 = 0\n0 + 0 = 0"), Some(b"\n0".to_vec()), "the answer is the number its digits name");
        assert_eq!(worked_next(b"5 758 * 5 + 2\n9 * 5 = "), Some(b"45".to_vec()), "her expression is answered as she wrote it");
        assert_eq!(worked_next(b"5 758 * 5 + 2\n8 * 5 = 40\n41 + 1 = "), Some(b"42".to_vec()));
        for none in [&b"7583 * 5 = \n7583 * 5 + 0\n3 + 5 = 8"[..], b"7583 + 5 = ", b"7 * 5 = 35", b"915 7 * 5 + 2\n7 * 5 = 35\n35 + 2 = 37\n37915", b"7583 * 5 = \nseven", b"07 * 5 = ", b"7583 * 12 = "] {
            assert_eq!(worked_next(none), None, "{}", String::from_utf8_lossy(none));
        }
    }

    /// [definition; the formal thread, December 2; the unfolding record §13] The rules world: the worked chain in a radix of 3 to 10
    /// is the world's steps from its bare question; a radix changes a record's answer and never the step; the table above a
    /// question holds each record its chain writes once among as many others, each a true record of the radix, no expression twice,
    /// drawn by the world's own mixer (the tool's fixtures); and a section's draw is never of the held radix nor a held expression.
    #[test]
    fn the_rules_world_writes_the_chain_in_any_radix_under_the_table_that_answers_it() {
        for key in 0..600u64 {
            let (a, m, b) = rules_draw(key, key % 4 == 0);
            assert!((3..=10).contains(&b) && (2..b).contains(&m) && a < u128::from(b).pow(5));
            let expression = format!("{} * {m}", numeral(a, b));
            assert_eq!(b == RULES_HELD_RADIX || held(expression.as_bytes()), key % 4 == 0, "{expression} in radix {b}");
            let (passage, chain, radix) = rules_record(key, key % 4 == 0);
            assert_eq!(radix, b);
            assert!(passage.ends_with(expression.as_bytes()));
            let question = format!("{expression} = ").into_bytes();
            let mut text = question.clone();
            while let Some(piece) = rules_next(&text, b) {
                text.extend_from_slice(&piece);
            }
            assert_eq!(text, [question.clone(), chain.clone()].concat(), "{expression} in radix {b}: the pieces from the bare question are the chain");
            assert_eq!(numeral_value(std::str::from_utf8(chain.rsplit(|&o| o == b'\n').next().unwrap()).unwrap(), b), a.checked_mul(u128::from(m)));
            let menu = rules_menu(a, m, b, key).unwrap();
            let whole = [question, chain].concat();
            let records: Vec<&[u8]> = whole.split(|&o| o == b'\n').filter(|l| l.windows(3).any(|w| w == b" = ") && !l.ends_with(b" = ")).collect();
            for record in &records {
                assert_eq!(menu.iter().filter(|line| line.as_slice() == *record).count(), 1, "{expression} in radix {b}: each record of the chain stands once in its table");
            }
            let lefts: Vec<&[u8]> = menu.iter().map(|line| &line[..line.windows(3).position(|w| w == b" = ").unwrap()]).collect();
            assert!(lefts.iter().enumerate().all(|(i, l)| !lefts[..i].contains(l)), "{expression} in radix {b}: no expression stands twice");
            for line in &menu {
                let text = std::str::from_utf8(line).unwrap();
                let (left, w) = text.split_once(" = ").unwrap();
                let words: Vec<&str> = left.split(' ').collect();
                let (u, v, w) = (numeral_value(words[0], b).unwrap(), numeral_value(words[2], b).unwrap(), numeral_value(w, b).unwrap());
                assert_eq!(w, if words[1] == "*" { u * v } else { u + v }, "{text} is a true record of radix {b}");
            }
        }
        let lines = |menu: Vec<Vec<u8>>| menu.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect::<Vec<_>>();
        assert_eq!(lines(rules_menu(180, 5, 7, 1).unwrap()), ["34 + 0 = 34", "21 + 3 = 24", "4 * 5 = 26", "21 + 5 = 26", "5 * 5 = 34", "3 + 2 = 5", "26 + 3 = 32", "3 * 6 = 24", "5 * 3 = 21", "3 * 5 = 21", "3 * 3 = 12", "24 + 4 = 31"]);
        assert_eq!((0..6).map(|k| rules_draw(k, false)).collect::<Vec<_>>(), [(732, 3, 4), (13, 3, 5), (6, 7, 9), (4419, 8, 9), (2, 3, 4), (5, 5, 6)]);
        assert_eq!((0..6).map(|k| rules_draw(k, true)).collect::<Vec<_>>(), [(167, 3, 6), (128, 3, 7), (2399, 6, 7), (1, 4, 7), (0, 4, 7), (47, 4, 7)]);
        assert_eq!(rules_record(2, false), (b"7 + 3 = 11\n6 * 7 = 46\n6 * 7".to_vec(), b"46".to_vec(), 9));
        assert_eq!(rules_next(b"3 * 5 = ", 7), Some(b"21".to_vec()), "a radix changes a record's answer");
        assert_eq!(rules_next(b"3 * 5 = ", 10), Some(b"15".to_vec()));
        assert_eq!(rules_next(b"345 * 5 + 0\n5 * 5 = 34\n34 + 0 = 34", 7), Some(b"\n4 34 * 5 + 3".to_vec()), "and never the step");
        assert_eq!(rules_product(180, 5, 7).unwrap().1, b"2424".to_vec());
        assert_eq!(rules_next(b"8 * 5 = ", 7), None, "a symbol that is no digit of the radix reads no chain");
        assert_eq!(rules_next(b"345 * 7 = ", 7), None);
        assert_eq!(rules_product(7583, 5, 10), worked_product(7583, 5));
    }

    /// [definition; the formal thread, December 3; the record of December 3] The table world: a record's chain is the world's
    /// steps from its bare question with nothing handed to the step but the text; every question of a chain is the question
    /// above it with one meeting replaced, and its last answer is the expression's value; a section's record holds no held letter
    /// and no held passage; and the draw is the world's own mixer's (the tool's fixtures).
    #[test]
    fn the_table_world_evaluates_an_expression_a_meeting_a_step_under_the_table_above_it() {
        assert_eq!(&table_held_letters(), b"egrsvw");
        for key in 0..600u64 {
            let keep = key % 4 == 0;
            let (passage, chain) = table_record(key, keep);
            assert_eq!(held(&passage), keep);
            assert!(keep || !passage.iter().chain(&chain).any(|c| table_held_letters().contains(c)), "a section's record writes no held letter");
            let question = [passage.clone(), b" = ".to_vec()].concat();
            let mut text = question.clone();
            while let Some(piece) = table_next(&text) {
                text.extend_from_slice(&piece);
            }
            assert_eq!(text, [question.clone(), chain.clone()].concat(), "key {key}: the pieces from the bare question are the chain");
            let whole = String::from_utf8(text).unwrap();
            let lines: Vec<&str> = whole.split('\n').collect();
            let menu = lines.iter().take_while(|l| table_line(l).is_some_and(|r| r.3.is_some())).count();
            let lefts: Vec<&str> = lines[..menu].iter().map(|l| l.split_once(" = ").unwrap().0).collect();
            let first = (0..menu).find(|&k| lefts[..k].contains(&lefts[k])).unwrap_or(menu);
            let values: std::collections::BTreeSet<u8> = lines[..first].iter().map(|l| l.as_bytes()[0]).collect();
            let signs: std::collections::BTreeSet<u8> = lines[..first].iter().map(|l| l.as_bytes()[2]).collect();
            assert!((2..=4).contains(&values.len()) && (1..=2).contains(&signs.len()) && first == values.len() * values.len() * signs.len(), "key {key}: a whole table");
            let last = table_read(std::str::from_utf8(passage.rsplit(|&o| o == b'\n').next().unwrap()).unwrap()).unwrap();
            assert!((2..=6).contains(&table_leaves(&last)));
            assert_eq!(chain.iter().filter(|&&o| o == b'\n').count(), 2 * (table_leaves(&last) - 2), "key {key}: a record and a question a meeting");
        }
        let record = |key, keep| {
            let (passage, chain) = table_record(key, keep);
            (String::from_utf8(passage).unwrap(), String::from_utf8(chain).unwrap())
        };
        assert_eq!(record(261, false), ("d & d = n\nn & n = d\nn & d = d\nd & n = n\nn & ( n & d ) & ( n & n )".into(), "\nn & d = d\nn & d & ( n & n ) = \nn & d = d\nd & ( n & n ) = \nn & n = d\nd & d = n".into()));
        assert_eq!(record(9, false), ("c * c = h\nc & h = c\nh * h = h\nh & h = h\nh * c = c\nc & c = h\nh & c = c\nc * h = c\nc & c * ( h & c )".into(), "\nc & c = h\nh * ( h & c ) = \nh & c = c\nh * c = c".into()));
        assert_eq!(record(323, true), ("k * q = k\nk * k = k\nq * k = q\nq * q = q\nq * q".into(), "q".into()));
        let under = |tail: &str| table_next(format!("a * a = b\na * b = a\nb * a = a\nb * b = b\n{tail}").as_bytes()).map(|piece| String::from_utf8(piece).unwrap());
        assert_eq!(under("a * b * b = ").as_deref(), Some("\na * b = a"));
        assert_eq!(under("a * b * b = \na * b = b").as_deref(), Some("\nb * b = "), "a record's answer is read as written");
        assert_eq!(under("a * b * b = \na * b = b\nb * b = ").as_deref(), Some("b"));
        assert_eq!(under("a * b = ").as_deref(), Some("a"));
        assert_eq!(under("a * ( b * a ) = ").as_deref(), Some("\nb * a = a"), "the first meeting is where two values stand with one sign between them");
        assert_eq!(under("a * ( b * a ) = \nb * a = a").as_deref(), Some("\na * a = "), "a meeting that stood alone takes its parentheses with it");
        assert_eq!(under("a * ( b * a * b ) = \nb * a = a").as_deref(), Some("\na * ( a * b ) = "));
        assert_eq!(under("a * b * b = \nb * b = ").as_deref(), Some("b"), "her expression is answered as she wrote it");
        assert_eq!(under("a * b * a = \na * b = a\na * a = b\nb * a * ( a * b ) = ").as_deref(), Some("\nb * a = a"));
        for none in ["a * b = a", "a * b * b = \na * b = a\na * b = a", "a * c = ", "a * b * b = \na * ", "a * ( b ) = ", "( a * b ) * b = ", ""] {
            assert_eq!(under(none), None, "{none}");
        }
        assert_eq!(table_next(b"a * b * b = "), None, "no table, no step");
    }

    /// [definition; the lead, November 21] The world answers brackets, copies and reversals as it answers sums, and its records are never held.
    #[test]
    fn the_world_answers_its_other_laws_and_writes_no_held_record() {
        assert_eq!(answer(b"( [ {"), Some(b"} ] )".to_vec()));
        assert_eq!(answer(b"( [ ] {"), Some(b"} )".to_vec()));
        assert_eq!(answer(b"( ]"), None, "a closer of another kind");
        assert_eq!(answer(b"( )"), None, "nothing stands open");
        assert_eq!(answer(b"copy 4 8 2 6"), Some(b"4 8 2 6".to_vec()));
        assert_eq!(answer(b"reverse 7 8 9"), Some(b"9 8 7".to_vec()));
        assert_eq!(answer(b"reverse 7 88"), None);
        assert_eq!(answer(b"3 + 4"), Some(b"7".to_vec()));
        assert_eq!(react(b"{ [ ( = ) ] }\n"), Reaction { read: 8, appended: b") ] }\n".to_vec() });
        assert_eq!(fnv(b"a"), 0xAF63_DC4C_8601_EC8C, "FNV-1a's published value for one octet");
        for kind in 0..KINDS.len() {
            for key in 0..400u64 {
                let (e, a) = record(kind, key);
                assert!(!held(&e), "a held record written");
                assert_eq!(answer(&e), Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                assert!(!a.is_empty());
                // the ruler's held stream: the same draw, kept only where no section writes it
                let (e, a) = record_held(kind, key);
                assert!(held(&e), "a held stream's record that a section writes");
                assert_eq!(answer(&e), Some(a), "{}", String::from_utf8_lossy(&e));
            }
        }
        assert_eq!(record(0, 7), record(0, 7), "a record is its key's");
    }

    /// [definition; the lead, November 30] The cross world moves every set under every move's word, answers each record by the world's
    /// one law, writes no held record, and holds its width, its set and its pair.
    #[test]
    fn the_cross_world_moves_every_set_and_holds_its_width_set_and_pair() {
        assert_eq!(answer(b"copy a q z"), Some(b"a q z".to_vec()));
        assert_eq!(answer(b"reverse A B C"), Some(b"C B A".to_vec()));
        assert_eq!(answer(b"close 3 7 1"), Some(b"8 2 6".to_vec()), "reversed, each its pair");
        assert_eq!(answer(b"close a b"), Some(b"y z".to_vec()));
        assert_eq!(answer(b"close ( [ {"), Some(b"} ] )".to_vec()), "a close on brackets is the world's close");
        assert_eq!(answer(b"copy a B"), None, "two sets");
        assert_eq!(answer(b"copy ) ]"), None, "a closer is no set's");
        assert!((0u8..=127).all(|b| mirror(b).is_none_or(|m| m != b && mirror(m) == Some(b))), "a pairing with no fixed point");
        let mut seen = std::collections::BTreeSet::new();
        for kind in 0..KINDS.len() {
            for key in 0..2000u64 {
                let (e, a) = cross_record(kind, key);
                assert!(!held(&e), "a held record written");
                assert_eq!(answer(&e), Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                let words: Vec<&str> = std::str::from_utf8(&e).unwrap().split(' ').collect();
                match KINDS[kind] {
                    "product" => {
                        assert!(words[0].len() != 4 && words[0].len() <= 5 && words[2].len() == 1, "{}", String::from_utf8_lossy(&e));
                        seen.insert((kind, words[0].len()));
                    }
                    "sum" | "difference" => {}
                    m => {
                        let set = set_of(words[1].as_bytes()[0]).unwrap();
                        assert!(set != 1 && !(m == "reverse" && set == 2), "{}", String::from_utf8_lossy(&e));
                        assert!((3..=8).contains(&words.len()));
                        seen.insert((kind, set));
                    }
                }
            }
        }
        assert_eq!(seen.iter().filter(|&&(k, _)| k == 2).count(), 4, "every width but the held one");
        // the wide products' world: its products the cross world's, every other kind the world's own
        for kind in 0..KINDS.len() {
            for key in 0..200u64 {
                let w = wide_record(kind, key);
                assert_eq!(w, if KINDS[kind] == "product" { cross_record(kind, key) } else { record(kind, key) });
            }
        }
        assert_eq!(seen.iter().filter(|&&(k, _)| k >= 3).count(), 8, "every set but the held one under every move, but the held pair");
        // the products' world: a wide product whatever the kind, the held width never written
        for kind in 0..KINDS.len() {
            for key in 0..200u64 {
                let (e, a) = product_record(kind, key);
                let words: Vec<&str> = std::str::from_utf8(&e).unwrap().split(' ').collect();
                assert!(words[1] == "*" && words[0].len() != 4 && answer(&e) == Some(a), "{}", String::from_utf8_lossy(&e));
            }
        }
        // the pair shown: the reversal on the capitals written, the lowercase letters held under every move, every other draw the same
        let mut shown = std::collections::BTreeSet::new();
        for kind in 0..KINDS.len() {
            for key in 0..2000u64 {
                let (e, a) = cross_record_shown(kind, key);
                assert!(!held(&e) && answer(&e) == Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                if kind >= 3 {
                    let set = set_of(e.split(|&b| b == b' ').nth(1).unwrap()[0]).unwrap();
                    assert_ne!(set, 1, "{}", String::from_utf8_lossy(&e));
                    shown.insert((kind, set));
                } else {
                    assert_eq!((e.clone(), a.clone()), cross_record(kind, key), "no kind but the moves is drawn otherwise");
                }
            }
        }
        assert_eq!(shown.len(), 9, "three sets under every move");
        // the mixed lines: half the copies and reversals, items of two sets or more, a quarter of their items marks, no lowercase letter
        let (mut lines, mut mixed, mut items, mut marks) = (0usize, 0usize, 0usize, 0usize);
        for kind in 0..KINDS.len() {
            for key in 0..4000u64 {
                let (e, a) = cross_record_mixed(kind, key, true);
                assert!(!held(&e) && answer(&e) == Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                let words: Vec<&str> = std::str::from_utf8(&e).unwrap().split(' ').collect();
                if matches!(KINDS[kind], "copy" | "reverse") {
                    lines += 1;
                    if mixed_items(&words[1..]).is_some() {
                        mixed += 1;
                        items += words.len() - 1;
                        marks += words[1..].iter().filter(|w| PUNCT.contains(&w.as_bytes()[0])).count();
                        assert!(words[1..].iter().all(|w| set_of(w.as_bytes()[0]) != Some(1)), "{}", String::from_utf8_lossy(&e));
                    }
                } else {
                    assert_eq!((e.clone(), a.clone()), cross_record_in(kind, key, true, false), "no other kind is drawn otherwise");
                }
            }
        }
        assert!((mixed * 100 / lines).abs_diff(50) <= 3 && (marks * 100 / items).abs_diff(50) <= 4, "{mixed} of {lines}, {marks} of {items}");
        for kind in 3..KINDS.len() {
            for key in 0..400u64 {
                let (e, a) = cross_record_mixed_unmarked(kind, key, true);
                assert!(answer(&e) == Some(a) && !e.iter().any(|b| PUNCT.contains(b)), "{}", String::from_utf8_lossy(&e));
            }
        }
        // [the formal thread's G62] moves at every length: one to forty-eight items with weight 1/L, every one answered, the lowercase
        // letters held, every other kind drawn as it stood
        let mut by_len = [0usize; 49];
        let mut moves = 0usize;
        for kind in 0..KINDS.len() {
            for key in 0..6000u64 {
                let (e, a) = cross_record_lengths(kind, key, true, true, true);
                assert!(!held(&e) && answer(&e) == Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                let words: Vec<&str> = std::str::from_utf8(&e).unwrap().split(' ').collect();
                if kind >= 3 {
                    assert!(words[1..].iter().all(|w| set_of(w.as_bytes()[0]) != Some(1)), "{}", String::from_utf8_lossy(&e));
                    if mixed_items(&words[1..]).is_none() {
                        by_len[words.len() - 1] += 1;
                        moves += 1;
                    }
                } else {
                    assert_eq!((e.clone(), a.clone()), cross_record_in(kind, key, true, false), "no other kind is drawn otherwise");
                }
            }
        }
        // of one set's moves, a share of 1/H₄₈ ≈ 0.224 at one item and H₇/H₄₈ ≈ 0.580 at seven or fewer, and some past forty
        let (one, seven, past) = (by_len[1], by_len[1..=7].iter().sum::<usize>(), by_len[41..=48].iter().sum::<usize>());
        assert!((one * 1000 / moves).abs_diff(224) <= 20 && (seven * 1000 / moves).abs_diff(580) <= 25 && past > 0, "{one} {seven} {past} of {moves}");
        assert_eq!(by_len[0], 0);
        assert_eq!(answer(b"reverse ! A 7"), Some(b"7 A !".to_vec()));
        assert_eq!(answer(b"close ! A"), None, "a mixed close has no pairing");
        for (kind, fix, why) in [(2, Some(4), "width"), (2, Some(2), "key"), (4, Some(1), "set"), (5, Some(2), "pair"), (3, Some(0), "key")] {
            let (e, a) = cross_record_held(kind, fix, why, 7);
            assert_eq!(answer(&e), Some(a));
            let words: Vec<&str> = std::str::from_utf8(&e).unwrap().split(' ').collect();
            let (set, width) = if kind == 2 { (None, Some(words[0].len() as u32)) } else { (set_of(words[1].as_bytes()[0]), None) };
            assert_eq!((set.or(width.map(|w| w as usize)), cross_hold(kind, set, width, &e, false)), (fix, Some(why)));
        }
    }

    /// [definition; the lead, December 3, the binary diet] A multiplier of one place writes the product's chain as before; a binary
    /// product's head multiplies a digit by a multiplier of several places and adds a carry of several; a sum's and a difference's chain
    /// writes three lines a place of the longer operand, every record true and never negative; and the binary draw is the reference's,
    /// draw for draw (`tools/unfold_world.py`, `binary_draw`).
    #[test]
    fn the_binary_world_works_a_product_a_sum_and_a_difference_in_the_products_form() {
        assert_eq!(chain_product(7583, 5, 10), worked_product(7583, 5), "a multiplier of one place writes the chain as before");
        let text = |lines: &[Vec<u8>]| lines.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect::<Vec<_>>().join("\n");
        let (lines, answer) = chain_product(11, 5, 2).unwrap();
        assert_eq!(
            (text(&lines), answer),
            ("1011 * 101 + 0\n1 * 101 = 101\n101 + 0 = 101\n1 101 * 101 + 10\n1 * 101 = 101\n101 + 10 = 111\n11 10 * 101 + 11\n0 * 101 = 0\n0 + 11 = 11\n111 1 * 101 + 1\n1 * 101 = 101\n101 + 1 = 110".to_string(), b"110111".to_vec())
        );
        let (lines, answer) = sum_chain(16, 7, true, 2).unwrap();
        assert_eq!((text(&lines[..3]), answer), ("10000 - 111 - 0\n1 + 0 = 1\n10 - 1 = 1".to_string(), b"1001".to_vec()), "a borrowed place is written as its numeral");
        assert_eq!(sum_chain(3, 7, true, 10), None, "a difference is written larger first");
        let value = |w: &[u8], b: u8| numeral_value(std::str::from_utf8(w).unwrap(), b).unwrap();
        let mut z = 0x6269_6E61_7279u64;
        for _ in 0..3000 {
            z = mix(z);
            let b = [2u8, 2, 3, 7, 10][(z % 5) as usize];
            let (x, y) = (u128::from(mix(z) % u64::from(b).pow(1 + (mix(z ^ 3) % 7) as u32)), u128::from(mix(z ^ 1) % u64::from(b).pow(1 + (mix(z ^ 4) % 7) as u32)));
            for minus in [false, true] {
                let (p, q) = if minus { (x.max(y), x.min(y)) } else { (x, y) };
                let (lines, answer) = sum_chain(p, q, minus, b).unwrap();
                assert_eq!(value(&answer, b), if minus { p - q } else { p + q });
                let places = |n: u128| numeral(n, b).len();
                assert_eq!(lines.len(), if p < u128::from(b) && q < u128::from(b) { 0 } else { 3 * places(p).max(places(q)) });
                for line in lines.iter().filter(|l| l.windows(3).any(|w| w == b" = ")) {
                    let t = std::str::from_utf8(line).unwrap();
                    let (left, right) = t.split_once(" = ").unwrap();
                    let w: Vec<&str> = left.split(' ').collect();
                    let (u, v) = (value(w[0].as_bytes(), b), value(w[2].as_bytes(), b));
                    assert_eq!(value(right.as_bytes(), b), if w[1] == "+" { u + v } else { u.checked_sub(v).expect("never negative") }, "{t}");
                }
            }
            let m = 2 + u128::from(mix(z ^ 2) % 38);
            assert_eq!(value(&chain_product(x, m, b).unwrap().1, b), x * m);
        }
        let draws: Vec<(u8, u128, u128)> = (0..8).map(|k| binary_draw(k, false, None)).collect();
        assert_eq!(draws, [(b'+', 15, 28), (b'*', 0, 3), (b'*', 8, 5), (b'+', 92, 8), (b'-', 12, 8), (b'*', 2, 5), (b'+', 11, 0), (b'*', 78, 3)], "the reference's draws");
        let held_draws: Vec<(u8, u128, u128)> = (0..4).map(|k| binary_draw(k, true, None)).collect();
        assert_eq!(held_draws, [(b'-', 11, 0), (b'*', 57, 7), (b'+', 2, 36), (b'*', 0, 6)]);
        assert_eq!(binary_record(4, false, Some(b'-')), (b"1100 - 1000".to_vec(), b"\n1100 - 1000 - 0\n0 + 0 = 0\n0 - 0 = 0\n0 110 - 100 - 0\n0 + 0 = 0\n0 - 0 = 0\n00 11 - 10 - 0\n0 + 0 = 0\n1 - 0 = 1\n100 1 - 1 - 0\n1 + 0 = 1\n1 - 1 = 0\n100".to_vec()));
        for k in 0..600 {
            for kind in [None, Some(b'*'), Some(b'+'), Some(b'-')] {
                let (op, x, y) = binary_draw(k, false, kind);
                assert!(kind.is_none_or(|o| o == op) && !held(&binary_expression(op, x, y)) && x < 256);
                assert!(if op == b'*' { (2..8).contains(&y) } else { y < 256 && (op != b'-' || x >= y) });
            }
        }
    }
}
