def main() raises:
    var r = range(3, -1, -2)
    r.step = 0
    print(next(r), r.__next__(), r.start)
    r.end = 4
    try:
        print(next(r))
    except err:
        print(err, r.start, r.idx)
    r.step = 2
    print(next(r), r.start)
