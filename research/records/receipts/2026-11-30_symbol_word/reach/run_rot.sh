#!/bin/bash
# For each class-indexed store: rotate it one step within the capitals and within the digits at a saved state, then read the code of
# the answer's items when the row asks for the source's symbol, the next or the previous (read-reach, the law, a host ruler).
S=${S:?the folder holding reach/ and the stand-in driver library}
U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; shift 2
export LD_LIBRARY_PATH=$S/nocard2; B=${B:?the athena binary}
cd $S/reach
for store in none "$@"; do
  if [ $store = none ]; then P=$ST; else P=$S/reach/planted.state; rm -f $P; python3 plant_store.py $store both $ST $P | cut -c1-80; fi
  sha=$(sha256sum $P | cut -d' ' -f1)
  for mv in copy:15 reverse:18; do move=${mv%%:*}; C=${mv##*:}; out=out_rot_${TAG}_${store}_$move; rm -rf $out
    $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 rot_$move.tsv $(sha256sum rot_$move.tsv | cut -d' ' -f1) $P $sha $out law > log_rot_${TAG}_${store}_$move.txt 2>&1 || tail -2 log_rot_${TAG}_${store}_$move.txt
    echo "== $TAG rotated: $store; $move"; python3 reach_table.py rot_$move.tsv $out/codes.tsv $C law | tail -n +2
  done
done
rm -f $S/reach/planted.state
