def main():
    var r = range(3)
    ref alias = r
    for i in r:
        alias = range(1)
        print(i, r.curr)
    for i in r^:
        print(i, r.end)
    var ranges = [range(1, 3), range(6, 8)]
    for i in ranges[1]:
        ranges[1] = range(7, 8)
        for j in ranges[1]:
            print(i, j)
    print(List[Int](r), List[Int](ranges[1]))
