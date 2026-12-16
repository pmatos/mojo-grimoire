def main() raises:
    var a = [range(3), range(6)]
    var keys: List[Int] = [8, 4]
    print(next(a[keys.index(4)]), next(a[1]^), a[1].curr)
    print(next(a.unsafe_get(0)), a[0].__next__())
    try:
        print(next(a[0]), next(a[keys.index(5)]))
    except err:
        print("miss", err)
    print(a[0].curr, a[1].curr)
