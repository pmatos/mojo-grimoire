def bump(mut n: Int) -> Int:
    n += 10
    print("bump", n)
    return n


def main():
    var t = (1, 2)
    var x = 3
    t[0] += bump(x)
    print(t)
