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
}
