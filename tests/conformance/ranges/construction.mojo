def main():
    var zero = range(-3)
    var pair = range(7, 2)
    var stride = range(7, 2, 1)
    var empty = range(4, 9, 0)
    print(zero.curr, zero.end)
    print(pair.start, pair.end)
    print(stride.start, stride.end, stride.step, stride.idx)
    print(empty.start, empty.end, empty.step, empty.idx)
