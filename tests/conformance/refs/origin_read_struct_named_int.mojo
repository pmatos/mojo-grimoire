struct Int(Movable):
    var b: Bool


def same(a: Int) -> ref [a] Int:
    return a


def main():
    print("ran")
