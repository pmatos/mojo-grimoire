def check(x: Int8) raises -> Int8:
    if x < 0:
        raise Error("neg")
    return x * 2


def main():
    try:
        print(check(100))
        print(check(Int8(100) + 100))
    except e:
        print(e)
