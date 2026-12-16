def main() raises:
    var a = range(1)
    a.curr = 9223372036854775807
    a.end = -9223372036854775807
    var b = range(0, 1)
    b.start = a.curr
    b.end = a.end
    var xs = List[Int](a)
    var ys = xs.__init__(b)
    print(xs, xs.capacity(), ys, ys.capacity())
    print(a[0], b[0])
    print(next(a), b.__next__())
    print(a.curr, b.start, a[0], b[0])
    print(a.__next__(), next(b))
    print(a.curr, b.start, List[Int](a), List[Int](b))
    try:
        print(next(a))
    except err:
        print(err)
    try:
        print(b.__next__())
    except err:
        print(err)
