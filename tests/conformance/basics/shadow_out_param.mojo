def mk(c: Bool, out r: Int):
    if c:
        var r = 5
        print("in", r)
    return 9


def main():
    print(mk(True))
