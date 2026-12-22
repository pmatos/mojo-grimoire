def main() raises:
    var r = range(0.0, 1.0, 0.25)
    print(next(r), next(r), r.start, r.idx, len(r))
    r.idx = 3
    print(next(r), r[2], r[-1])
    try:
        print(next(r))
    except e:
        print(e)
