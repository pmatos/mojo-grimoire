def main() raises:
    var rs = [[range(3), range(6)]]
    ref r = rs[0][1]
    ref pos = r.curr
    ref stop = r.end
    var copy = r^
    pos = 2
    stop = 5
    ref it = iter(r)
    it.curr += 1
    for i in r:
        print(i, next(r), pos)
        stop += 1
    print(List[Int](copy), List[Int](it), List[Int](r))
    r = range(2)
    print(pos, stop, rs[0][0].end)
