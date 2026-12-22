from std.format.tstring import TString


def f(x: TString) -> Int:
    print(x)
    return 1


def main():
    var n = 3
    print(f(t"{n}"))
