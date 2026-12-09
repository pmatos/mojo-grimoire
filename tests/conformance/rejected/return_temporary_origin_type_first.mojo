def pick(ref x: Int) -> ref [x] Int:
    return x


def twice(ref y: Int) -> ref [y] Bool:
    return pick(1)


def main():
    var x = 1
    print(twice(x))
