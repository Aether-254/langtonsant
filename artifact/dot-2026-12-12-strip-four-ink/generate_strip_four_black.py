"""Generate the four-column black-budget potentials.

Run with python3 -B generate_strip_four_black.py.  The neighboring
generator modules supply row_step, admissible and the trie printer.
Prices are 42 minus the maximum of elapsed - 30*initial_black over
finite upper returns. The proof only uses their local inequalities.
"""

from generate_strip_four_rates import admissible, emit
from generate_strip_four_trie import row_step


def enumerate_rows(allowed):
    costs = {}

    def record(initial, lower, upper, spent):
        key = lower, upper, initial
        costs[key] = max(costs.get(key, 0), spent)

    def scan(initial, mask, below, lower, upper, spent):
        record(initial, lower, upper, spent)
        for half in (0, 1):
            lo = lower + (half,) if below else lower
            hi = upper if below else upper + (1 - half,)
            if lo not in allowed or hi not in allowed:
                continue
            move = row_step(mask, 0, not below, half)
            record(initial, lo, hi, spent + int(move is not None))
            if move is None:
                continue
            new_mask, down, out = move
            if down:
                lo += (out,)
            else:
                hi += (1 - out,)
            if lo in allowed and hi in allowed:
                scan(initial, new_mask, down, lo, hi, spent + 2)

    for mask in range(16):
        scan(mask, mask, True, (), (), 0)
    return costs


def compute(allowed):
    edges = enumerate_rows(allowed)
    prices = [{w: 512 if w else 42 for w in allowed} for _ in (0, 1)]
    for _ in range(64):
        candidate = [row.copy() for row in prices]
        for (lower, upper, mask), spent in edges.items():
            for p in (0, 1):
                black = (mask ^ (15 * p)).bit_count()
                value = prices[1 - p][upper] + 30 * black - spent
                candidate[p][lower] = min(candidate[p][lower], value)
        if candidate == prices:
            return prices
        prices = candidate
    raise RuntimeError("black-budget prices did not stabilize")


if __name__ == "__main__":
    words = admissible()
    black_prices, white_prices = compute(words)
    emit(words, [black_prices, white_prices])
