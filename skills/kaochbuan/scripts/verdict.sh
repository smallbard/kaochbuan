#!/bin/sh
# Waits for what `kaochbuan test --watch` or `kaochbuan watch` says of an edit, then prints it without the tests that pass.
# usage: verdict.sh [--fast] test|watch <log> <lines to skip> [<seconds>]
# --fast: does not wait for rustc, which is often the slowest.
# Exit code: 0 all is well, 1 a test fails or the code has an error, 2 no verdict in time.
rustc='^[[]kaochbuan[]] cargo check: '
if [ "$1" = --fast ]; then
    shift
    rustc=
fi
mode=$1 log=$2 skip=$3 limit=${4:-100}
# What kaochbuan says of an edit. An answer of rustc that comes before it is that of the previous version.
edit='reloaded in|not run again|previous version keeps running|restarting:'
# With `test`, new code says nothing until the tests have run.
case $mode in
test) effect='waiting for a change|not run again|previous version keeps running' ;;
watch) effect='waiting for a change|reloaded in|project (loaded|ready) in|previous version keeps running' ;;
*) log= ;;
esac
if [ ! -f "$log" ] || [ -z "$skip" ]; then
    echo "usage: verdict.sh [--fast] test|watch <log> <lines to skip> [<seconds>]" >&2
    exit 2
fi
new() { tail -n +$((skip + 1)) "$log"; }
show() {
    new | grep -vE '^test .* \.\.\. (ok|ignored.*)$|^$' | awk '
        { l[NR] = $0 }
        END {
            if (NR > 80) print "verdict.sh: " NR - 80 " more lines before these, in the log"
            for (i = NR > 80 ? NR - 79 : 1; i <= NR; i++) print l[i]
        }'
}
checked() {
    new | awk -v rustc="$rustc" -v edit="^[[]kaochbuan[]] .*($edit)" '
        $0 ~ rustc { ok = 1 }
        $0 ~ edit && !seen { seen = 1; ok = $0 ~ rustc }
        END { exit !ok }'
}
seconds() { cut -d. -f1 /proc/uptime; }
restarting() { new | grep -E '^\[kaochbuan\] (restarting:|project (loaded|ready) in)' | tail -n 1 | grep -q restarting; }

end=$(($(seconds) + limit)) size=-1 still=0
while [ "$(seconds)" -lt "$end" ]; do
    if new | grep -q '^Error: '; then
        show
        exit 2
    fi
    # The program itself can write without end.
    now=$(new | grep -c '^\[kaochbuan\]')
    if [ "$now" = "$size" ]; then still=$((still + 1)); else still=0 size=$now; fi
    # Tests and rustc have both answered, and nothing more has come for a moment.
    if [ "$still" -ge 2 ] && new | grep -qE "^\[kaochbuan\] .*($effect)" &&
        checked && ! restarting; then
        show
        new | grep -q '^\[kaochbuan\] cargo check: ' || echo "verdict.sh: rustc has not answered yet"
        # Only the last answers count. A target that is not run again keeps its previous one, before the skipped lines.
        awk -v skip="$skip" '
            /^\[kaochbuan\] .*, in .*; waiting for a change/ {
                target = $0
                sub(/: [^:]*, in .*/, "", target)
                bad[target] = !/: ok, in /
                bad["code"] = 0
            }
            NR <= skip { next }
            /^\[kaochbuan\] cargo check: / { bad["check"] = !/cargo check: ok/ }
            /^\[kaochbuan\] reloaded in/ { bad["code"] = 0 }
            /previous version keeps running|cannot be translated and will panic/ { bad["code"] = 1 }
            END { for (k in bad) if (bad[k]) exit 1 }' "$log"
        exit
    fi
    # rustc has answered for some time, and kaochbuan has nothing to say.
    if [ "$skip" -gt 0 ] && [ "$still" -ge 20 ] && [ "$now" -gt 0 ] &&
        ! new | grep '^\[kaochbuan\]' | grep -qv '^\[kaochbuan\] cargo check: '; then
        show
        echo "verdict.sh: kaochbuan sees no change in the code. Is the edit saved, and different? If so, the last answer holds" >&2
        exit 2
    fi
    sleep 0.25
done
show
echo "verdict.sh: no complete verdict after $limit s" >&2
exit 2
