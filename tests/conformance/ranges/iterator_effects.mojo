def main():
    var r = range(3, 10, 3)
    try:
        print(r.start, next(r), r.start, r.__next__(), r.start)
        print("partial", next(r), next(r))
    except err:
        print("caught", err)
    finally:
        print("end", r.start, r.end, r.idx)
    r.end = 13
    try:
        r.start += next(r)
        print(r.start)
    except err:
        print("unexpected", err)
