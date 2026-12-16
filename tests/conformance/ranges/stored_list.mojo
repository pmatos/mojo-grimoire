def main():
    var r = range(-3, 5, 2)
    var a = r
    var b = r.copy()
    var c = r^
    ref alias = r
    alias.start += 2
    a.step = 3
    b.end = 1
    c.idx = 1
    print(List[Int](r), List[Int](a), List[Int](b), List[Int](c))
    var xs: List[Int] = [9]
    var built = xs.__init__(r^)
    print(xs, built, List[Int](r))
