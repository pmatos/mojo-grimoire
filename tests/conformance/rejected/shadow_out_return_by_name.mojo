def value(out x: Int, take_shadow: Bool):
    if take_shadow:
        var x = 4
        return x
    x = 2


def main():
    print(value(True))
    print(value(False))
