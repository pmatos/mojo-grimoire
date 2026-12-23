def f(raises: Int, `where`: Int):
    print(`raises`, where)


def main():
    f(1, where=2)
    f(`where`=4, raises=3)
    var `thin` = 5
    print(thin)
    var out = 6
    print(`out`)
