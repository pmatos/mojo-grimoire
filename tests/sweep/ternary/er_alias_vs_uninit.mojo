def inc(mut n: Int):
    n += 1
    print("inc", n)


def main():
    var c = True
    var x: Int
    var y = 1
    inc(x if c else y)
