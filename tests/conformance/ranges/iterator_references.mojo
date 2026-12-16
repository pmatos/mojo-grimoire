def main() raises:
    var r = range(5)
    ref alias = r
    ref copy = iter(r^)
    ref first = next(alias)
    ref second = r^.__next__()
    first += 10
    second += 20
    print(first, second, alias.curr, copy.curr)
    print(next(copy), next(r^))
    print(List[Int](alias), List[Int](copy))
