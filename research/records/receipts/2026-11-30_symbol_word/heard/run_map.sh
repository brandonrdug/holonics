#!/bin/bash
# run_map.sh STATE TAG [ROWS]: lock_sets.py's table at every tick and head of a saved state (a host ruler; sixteen reads, four at a time)
S=${S:?}; U=${U:?}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; rows=${3:-sets_rows.tsv}; B=${B:?}; export LD_LIBRARY_PATH=$S/nocard2
cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1); rsha=$(sha256sum $rows | cut -d' ' -f1)
one() { t=$1; h=$2; out=out_map_${TAG}_${t}_${h}; rm -rf $out
  $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows $rsha $ST $sha $out heard:$t:$h > log_map_${TAG}_${t}_${h}.txt 2>&1
  python3 lock_sets.py $rows $out/heard.tsv | sed "s/^/tick=$t head=$h | /" > map_${TAG}_${t}_${h}.txt; }
for t in 0 1 2 3; do for h in 0 1 2 3; do one $t $h & done; wait; done
cat map_${TAG}_?_?.txt > map_${TAG}.txt; rm -f map_${TAG}_?_?.txt; date -u +%H:%M:%SZ
