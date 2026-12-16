def main():
    var r = range(6, 20, 4)
    var xs = List[Int](r)
    try:
        print(xs.index(next(r)))
        print(xs.index(next(r), 2))
    except err:
        print("search", err)
    var rest = List[Int](iter(r))
    print(rest, rest.capacity(), r.start)
    try:
        next(r)
        next(r)
        print(xs.index(next(r)))
    except err:
        print("cursor", err)
    var done = List[Int](r)
    print(done, done.capacity(), r.start)
