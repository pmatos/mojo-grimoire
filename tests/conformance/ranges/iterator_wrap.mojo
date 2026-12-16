def main() raises:
    var up = range(9223372036854775806, 9223372036854775807, 3)
    var down = range(-9223372036854775807, -9223372036854775808, -3)
    print(next(up), down.__next__())
    print(up.start, up.idx, down.start, down.idx)
    print(List[Int](up), List[Int](down))
    up.start = 2
    up.end = 6
    var copy = iter(up)
    try:
        print(next(copy))
    except err:
        print(err, copy.start, copy.idx)
    up.idx = 0
    print(next(up), List[Int](up))
