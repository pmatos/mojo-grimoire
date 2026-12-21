def bump(mut n: Int) -> Int:
    n += 10
    print("bump", n)
    return n


def main():
    var x = 1
    var t = (bump(x), x)
    print(t)
