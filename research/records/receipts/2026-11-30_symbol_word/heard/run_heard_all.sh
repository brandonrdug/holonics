#!/bin/bash
# run_heard_all.sh: the source's share of each tick and head's row at the copy and reverse answer places (the two-stream pass;
# read-reach's setting heard:TICK:HEAD, a host ruler; sixteen reads, four at a time, about 15 s each)
S=${S:?the folder holding reach/ and the stand-in driver library}
U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=${ST:?the state}; B=${B:?the athena binary}; export LD_LIBRARY_PATH=$S/nocard2
cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1); rows=forced_rows.tsv; rsha=$(sha256sum $rows | cut -d' ' -f1)
one() { t=$1; h=$2; out=out_heard_all_${t}_${h}; rm -rf $out
  $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows $rsha $ST $sha $out heard:$t:$h > /dev/null 2>&1
  python3 heard_forms.py $rows $out/heard.tsv 0 | grep '^SET' | sed "s/^SET/SHARE tick=$t head=$h/" > heard_all_${t}_${h}.txt; rm -rf $out; }
for t in 0 1 2 3; do for h in 0 1 2 3; do one $t $h & done; wait; done
cat heard_all_?_?.txt > heard_all_DKz400.txt; rm -f heard_all_?_?.txt; date -u
