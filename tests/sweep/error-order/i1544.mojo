def count(n: Int) -> Int:
    return n + 1


def main():
    var r = True
    ref x = count(r)
    print(x)
