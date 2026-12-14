def same(ref x: Int) -> ref[x] Int:
    return x


def add(mut x: Int) -> Int:
    x += 2
    return x


def main():
    var n = 1
    for i in range(same(n), add(n) + 4, add(n)):
        print(i, n)
    print("end", n)
