def main():
    var t = (1, 2)
    var a, b, = t
    print(a, b)
    a, b, = (3, 4)
    print(a, b)
    a, = (5,)
    print(a)
    (a, b,) = t
    print(a, b)
    for (c, d,) in [t]:
        print(c, d)
