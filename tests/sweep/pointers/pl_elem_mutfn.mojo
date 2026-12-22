def grow(mut l: List[Int]):
    l.append(9)


def main():
    var xs: List[Int] = [1, 2]
    var r = Pointer(to=xs[0])
    grow(xs)
    print(r[])
