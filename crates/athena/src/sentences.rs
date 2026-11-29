//! [definition; the lead, November 29, Brandon's direction of 19:15 UTC through the coordinator, and the composition review of 19:06 UTC]
//! **The sentence world, one level up from the arithmetic world**: a regular language of sentences whose grammar recurs over a closed
//! lexicon, each record `EXPRESSION = ANSWER` as the arithmetic world writes its records ([`crate::world`]), and each answer fixed by
//! agreement with words that stand away from its places. Agreement does the carry's job: a subject's number crosses the phrases between
//! it and its verb as a carry crosses digits, and nested clauses close their verbs innermost first as brackets close. Terrain at the
//! exterior, an authored routine (CLAUDE.md, "No catered machinery": a terrain may generate its truth with authored routines); no receiver
//! of the machine computes an answer, and the machine meets only the bytes at the places the comparison reads.
//!
//! The lexicon's one law of selection: each noun has its own intransitive verb and its own transitive verb (a noun's place in [`NOUNS`]
//! modulo six, and five times it plus one modulo six), so a verb is fixed by its subject as a closer by its opener. Its kinds:
//!
//! ```text
//! agree    the dog near the old wolves =                runs            the head's verb, agreeing with the head across 0 to 2 phrases
//! nest     the dog that the cats that the man =         finds follow runs   each clause's verb, innermost first, agreeing with its own subject
//! tense    yesterday the foxes behind a horse =         sang            the head's verb in the time word's tense (past: one form)
//! plural   plural the dog watches a cat =               the dogs watch some cats   every slot carried into the plural
//! ```
//!
//! Why: on W136k she wrote 67 of 96 held arithmetic records whole and closed brackets six deep, nearly every miss a carry or borrow lost
//! at a crossing, while no prose sentence held (the composition review of November 29): composition carries where one law recurs over
//! short chains of units, and a sentence world whose grammar recurs gives her words the slots their neighbours fill.

/// The nouns: singular and plural.
pub const NOUNS: [(&str, &str); 12] = [
    ("dog", "dogs"),
    ("cat", "cats"),
    ("bird", "birds"),
    ("child", "children"),
    ("man", "men"),
    ("woman", "women"),
    ("mouse", "mice"),
    ("fox", "foxes"),
    ("wolf", "wolves"),
    ("horse", "horses"),
    ("goose", "geese"),
    ("baby", "babies"),
];

/// The intransitive verbs: third person singular, plural, past.
pub const INTRANSITIVE: [(&str, &str, &str); 6] = [
    ("runs", "run", "ran"),
    ("sings", "sing", "sang"),
    ("sleeps", "sleep", "slept"),
    ("jumps", "jump", "jumped"),
    ("swims", "swim", "swam"),
    ("waits", "wait", "waited"),
];

/// The transitive verbs: third person singular, plural, past.
pub const TRANSITIVE: [(&str, &str, &str); 6] = [
    ("follows", "follow", "followed"),
    ("watches", "watch", "watched"),
    ("hears", "hear", "heard"),
    ("finds", "find", "found"),
    ("carries", "carry", "carried"),
    ("sees", "see", "saw"),
];

/// The determiners: singular and plural (`the` is both; `that` is the clauses' word alone).
pub const DETERMINERS: [(&str, &str); 4] = [("the", "the"), ("a", "some"), ("this", "these"), ("each", "all")];

pub const ADJECTIVES: [&str; 6] = ["red", "small", "old", "quiet", "bright", "tired"];
pub const PREPOSITIONS: [&str; 4] = ["near", "behind", "with", "under"];
/// The time words and whether each sets the past.
pub const TIMES: [(&str, bool); 4] = [("today", false), ("now", false), ("yesterday", true), ("before", true)];

/// The sentence world's kinds of record.
pub const KINDS: [&str; 4] = ["agree", "nest", "tense", "plural"];

fn intransitive(noun: usize) -> usize {
    noun % INTRANSITIVE.len()
}

fn transitive(noun: usize) -> usize {
    (5 * noun + 1) % TRANSITIVE.len()
}

/// A noun phrase: its determiner, its adjective if any, its noun and its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Phrase {
    det: usize,
    adj: Option<usize>,
    noun: usize,
    plural: bool,
}

impl Phrase {
    fn words(&self) -> Vec<&'static str> {
        let (s, p) = DETERMINERS[self.det];
        let mut w = vec![if self.plural { p } else { s }];
        if let Some(a) = self.adj {
            w.push(ADJECTIVES[a]);
        }
        let (s, p) = NOUNS[self.noun];
        w.push(if self.plural { p } else { s });
        w
    }
}

fn verb(forms: (&'static str, &'static str, &'static str), plural: bool, past: bool) -> &'static str {
    if past {
        forms.2
    } else if plural {
        forms.1
    } else {
        forms.0
    }
}

/// The record of sentence kind `kind` at draw `key`: its expression and its answer, never [`crate::world::held`] (a held draw is drawn
/// again).
pub fn record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    drawn(kind, key, false)
}

/// A held record of sentence kind `kind` at draw `key`, for a panel: drawn as [`record`] draws, keeping the first held expression.
pub fn held_record(kind: usize, key: u64) -> (Vec<u8>, Vec<u8>) {
    drawn(kind, key, true)
}

fn drawn(kind: usize, key: u64, held: bool) -> (Vec<u8>, Vec<u8>) {
    let mut z = crate::world::mix(key ^ (kind as u64 + 1).wrapping_mul(0x7365_6e74_656e_6365));
    loop {
        let mut draw = |n: usize| {
            z = crate::world::mix(z);
            (z % n as u64) as usize
        };
        let phrase = |adjective: bool, draw: &mut dyn FnMut(usize) -> usize| {
            let plural = draw(2) == 1;
            Phrase { det: draw(DETERMINERS.len()), adj: (adjective && draw(2) == 1).then(|| draw(ADJECTIVES.len())), noun: draw(NOUNS.len()), plural }
        };
        let (words, answer): (Vec<&str>, Vec<&str>) = match KINDS[kind % KINDS.len()] {
            "agree" => {
                let head = phrase(true, &mut draw);
                let mut w = head.words();
                for _ in 0..draw(3) {
                    w.push(PREPOSITIONS[draw(PREPOSITIONS.len())]);
                    w.extend(phrase(true, &mut draw).words());
                }
                (w, vec![verb(INTRANSITIVE[intransitive(head.noun)], head.plural, false)])
            }
            "nest" => {
                let depth = 1 + draw(3);
                let subjects: Vec<Phrase> = (0..=depth).map(|_| phrase(false, &mut draw)).collect();
                let mut w = Vec::new();
                for (i, s) in subjects.iter().enumerate() {
                    if i > 0 {
                        w.push("that");
                    }
                    w.extend(s.words());
                }
                let mut a: Vec<&str> = subjects[1..].iter().rev().map(|s| verb(TRANSITIVE[transitive(s.noun)], s.plural, false)).collect();
                a.push(verb(INTRANSITIVE[intransitive(subjects[0].noun)], subjects[0].plural, false));
                (w, a)
            }
            "tense" => {
                let (time, past) = TIMES[draw(TIMES.len())];
                let head = phrase(true, &mut draw);
                let mut w = vec![time];
                w.extend(head.words());
                if draw(2) == 1 {
                    w.push(PREPOSITIONS[draw(PREPOSITIONS.len())]);
                    w.extend(phrase(false, &mut draw).words());
                }
                (w, vec![verb(INTRANSITIVE[intransitive(head.noun)], head.plural, past)])
            }
            _ => {
                let subject = Phrase { plural: false, ..phrase(false, &mut draw) };
                let object = Phrase { plural: false, ..phrase(false, &mut draw) };
                let v = TRANSITIVE[transitive(subject.noun)];
                let mut w = vec!["plural"];
                w.extend(subject.words());
                w.push(v.0);
                w.extend(object.words());
                let mut a = Phrase { plural: true, ..subject }.words();
                a.push(v.1);
                a.extend(Phrase { plural: true, ..object }.words());
                (w, a)
            }
        };
        let expression = words.join(" ").into_bytes();
        if crate::world::held(&expression) == held {
            return (expression, answer.join(" ").into_bytes());
        }
    }
}

/// A noun phrase read from `words` at `at`: its noun and its number, and the place after it; `None` where no phrase stands there or its
/// determiner's number and its noun's disagree.
fn read_phrase(words: &[&str], at: usize, adjective: bool) -> Option<(usize, bool, usize)> {
    let det = *words.get(at)?;
    let (sg, pl) = (DETERMINERS.iter().any(|d| d.0 == det), DETERMINERS.iter().any(|d| d.1 == det));
    if !sg && !pl {
        return None;
    }
    let mut at = at + 1;
    if adjective && words.get(at).is_some_and(|w| ADJECTIVES.contains(w)) {
        at += 1;
    }
    let word = *words.get(at)?;
    let (noun, plural) = NOUNS.iter().enumerate().find_map(|(i, &(s, p))| if s == word { Some((i, false)) } else if p == word { Some((i, true)) } else { None })?;
    if (plural && !pl) || (!plural && !sg) {
        return None;
    }
    Some((noun, plural, at + 1))
}

/// [definition] **What the sentence world answers to an expression**, or `None` where it reads none: the inverse of [`record`] over the
/// lexicon, read word by word.
pub fn answer(expression: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(expression).ok()?.trim_matches(' ');
    let words: Vec<&str> = text.split(' ').filter(|w| !w.is_empty()).collect();
    let first = *words.first()?;
    let out: Vec<&str> = if first == "plural" {
        let (subject, sp, at) = read_phrase(&words, 1, false)?;
        let v = TRANSITIVE[transitive(subject)];
        if sp || words.get(at) != Some(&v.0) {
            return None;
        }
        let (object, op, end) = read_phrase(&words, at + 1, false)?;
        if op || end != words.len() {
            return None;
        }
        let det = |w: &str| DETERMINERS.iter().find(|d| d.0 == w).map(|d| d.1);
        vec![det(words[1])?, NOUNS[subject].1, v.1, det(words[at + 1])?, NOUNS[object].1]
    } else if let Some(&(_, past)) = TIMES.iter().find(|t| t.0 == first) {
        let (head, plural, mut at) = read_phrase(&words, 1, true)?;
        if at < words.len() {
            if !PREPOSITIONS.contains(&words[at]) {
                return None;
            }
            at = read_phrase(&words, at + 1, false)?.2;
        }
        if at != words.len() {
            return None;
        }
        vec![verb(INTRANSITIVE[intransitive(head)], plural, past)]
    } else if words.contains(&"that") {
        let (mut subjects, mut at) = (Vec::new(), 0usize);
        loop {
            let (noun, plural, next) = read_phrase(&words, at, false)?;
            subjects.push((noun, plural));
            match words.get(next) {
                Some(&"that") => at = next + 1,
                None => break,
                Some(_) => return None,
            }
        }
        let mut a: Vec<&str> = subjects[1..].iter().rev().map(|&(n, p)| verb(TRANSITIVE[transitive(n)], p, false)).collect();
        a.push(verb(INTRANSITIVE[intransitive(subjects[0].0)], subjects[0].1, false));
        a
    } else {
        let (head, plural, mut at) = read_phrase(&words, 0, true)?;
        while at < words.len() {
            if !PREPOSITIONS.contains(&words[at]) {
                return None;
            }
            at = read_phrase(&words, at + 1, true)?.2;
        }
        vec![verb(INTRANSITIVE[intransitive(head)], plural, false)]
    };
    Some(out.join(" ").into_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sentence world answers its own records as it writes them, never writes a held one, and reads agreement across what stands
    /// between a word and the word it agrees with.
    #[test]
    fn the_sentence_world_answers_its_records_by_agreement() {
        assert_eq!(answer(b"the dog near the old trees"), None, "a noun outside the lexicon");
        assert_eq!(answer(b"the dog near the old wolves"), Some(b"runs".to_vec()));
        assert_eq!(answer(b"the dogs near a fox"), Some(b"run".to_vec()));
        assert_eq!(answer(b"a dogs"), None, "a determiner that disagrees with its noun");
        assert_eq!(answer(b"the dog that the cats that the man"), Some(b"finds follow runs".to_vec()));
        assert_eq!(answer(b"yesterday the foxes behind a horse"), Some(b"sang".to_vec()));
        assert_eq!(answer(b"now the fox"), Some(b"sings".to_vec()));
        assert_eq!(answer(b"plural the dog watches a cat"), Some(b"the dogs watch some cats".to_vec()));
        assert_eq!(answer(b"plural the dog sees a cat"), None, "a verb its subject does not take");
        for kind in 0..KINDS.len() {
            for key in 0..400u64 {
                let (e, a) = record(kind, key);
                assert!(!crate::world::held(&e), "a held record written");
                assert_eq!(answer(&e), Some(a.clone()), "{}", String::from_utf8_lossy(&e));
                assert!(!a.is_empty());
            }
        }
        assert_eq!(record(2, 7), record(2, 7), "a record is its key's");
        let (e, a) = held_record(1, 3);
        assert!(crate::world::held(&e) && answer(&e) == Some(a));
    }
}
