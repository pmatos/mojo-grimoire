def g(mut n: Int) -> Int:
    n += 1
    return n


def main():
    var n = 1
    var d = {n, g(n), g(n), n}
    print(d)
