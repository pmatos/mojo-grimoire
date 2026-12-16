def bump(mut n: Int) -> Int:
    n += 1
    return 1


def main():
    var r = range(2, 10, 2)
    print(r[bump(r.start)], r.start)
    print(r[1], bump(r.start), r.start)
    print(r.__getitem__(bump(r.step)), r.step)
