def bump(mut x: Int) -> Int:
    x += 1
    return x


def main():
    var x = 1
    print([x], bump(x))
    print([x] == [bump(x)])
