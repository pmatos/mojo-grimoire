def main() raises:
    var r = range(-2, 2)
    print(next(r))
    var a = iter(r)
    var b = r.__iter__()
    for i in iter(a):
        print(i, next(a), next(r))
    print(List[Int](r), List[Int](a), List[Int](b))
    print(b.__next__(), next(b), next(b))
