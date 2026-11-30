#!/bin/bash
# run_rot17.sh STATE TAG : rotate one store within the 17 lowercase letters outside the moves' words, read the six asks at each item
S=${S:?the folder holding reach/ and the stand-in driver library}
U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; export LD_LIBRARY_PATH=$S/nocard2; B=${B:?the athena binary}
cd $S/reach
for store in none enc moment_before before; do
  ( if [ $store = none ]; then P=$ST; else P=$S/reach/planted17_$store.state; rm -f $P; python3 plant_store.py $store free17 $ST $P | cut -c1-70; fi
    out=out_rot17_${TAG}_$store; rm -rf $out
    $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 rot17.tsv $(sha256sum rot17.tsv | cut -d' ' -f1) $P $(sha256sum $P | cut -d' ' -f1) $out law > log_rot17_${TAG}_$store.txt 2>&1 || tail -2 log_rot17_${TAG}_$store.txt
    [ $store = none ] || rm -f $P ) &
done; wait
python3 - "$TAG" <<'PY'
import sys, collections
rows = [l.split('\t') for l in open('rot17.tsv').read().splitlines()]
print('rotated within the 17 letters | mean probability at an item\'s place: itself  its capital | the next letter  its capital | the letter before  its capital')
for store in ('none', 'enc', 'moment_before', 'before'):
    p = collections.defaultdict(list)
    for line in open(f'out_rot17_{sys.argv[1]}_{store}/codes.tsv'):
        w = line.rstrip('\n').split('\t')
        try: r, place, code = int(w[0]), int(w[2]), int(w[3])
        except ValueError: continue
        if place == len(rows[r][1]): p[rows[r][0].split(':')[0]].append(2 ** (-code / 2 ** 20))
    m = lambda k: sum(p[k]) / len(p[k])
    print(f'{store:14s} | {m("itself"):.3f}  {m("capital"):.3f} | {m("next"):.3f}  {m("nextcap"):.3f} | {m("prev"):.3f}  {m("prevcap"):.3f}   (n={len(p["itself"])})')
PY
date -u
