#!/usr/bin/env bash
# The opening's omitted return on C′ laps 0, 23 and 45, on the card under its lock.
set -u
W=${W:?the worktree at c6ce14204}
R=${R:?the C-prime race directory of saved laps}
TRAIN=${TRAIN:?the race passage TRAIN.classes}
TRAIN_SHA=3f64e8a5a02a549c046cd28c2e38309004e755d8c384e1bdd641ba249398e283
BIN=$W/target/release/examples/opening_return
OUT=$W/.local/run
echo "READ_START bin=$(sha256sum $BIN | cut -c1-64) head=$(git -C $W rev-parse HEAD) at=$(date -u +%FT%TZ)"
for pair in 0:1aa672665581f3a62227d7759fd003b5b8c3032bfccdc2de1d6d6fee6c43ffc1 23:f2ab18d74b5df70d92ff9742c0184228586496a8efe9538972c023e826180e82 45:c7979de4bb61df8a04193f9fd8e76ad5fc7d7a12d6ce3b1e62ee6190d3d14ada; do
  lap=${pair%%:*}; sha=${pair#*:}
  flock -w 60 ${LOCK:?the card lock .local/gpu.lock} \
    python3 -I $OUT/measure.py $lap \
    timeout 120 $BIN $R/lap$lap/STATE.0 $sha $TRAIN $TRAIN_SHA 320 128 16 16 1,2,4 > $OUT/lap$lap.log 2>&1
  echo "lap=$lap rc=$? $(grep -c OPENING_RETURN $OUT/lap$lap.log) lines; $(tail -1 $OUT/lap$lap.log)"
done
echo "READ_DONE at=$(date -u +%FT%TZ)"
