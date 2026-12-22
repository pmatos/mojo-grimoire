def bump(mut n: Int) -> Bool:
    n += 1
    return n > 1


def main():
    var n = 1
    print(n if bump(n) else -n)
    print(n + (n if bump(n) else -n))
