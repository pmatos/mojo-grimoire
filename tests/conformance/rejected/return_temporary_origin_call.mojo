def pick(ref x: Int) -> ref [x] Int:
    return x


def forty_two() -> Int:
    return 42


def twice(ref y: Int) -> ref [y] Int:
    return pick(forty_two())


def main():
    var x = 1
    print(twice(x))
