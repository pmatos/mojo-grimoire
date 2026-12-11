def mk(n: Int, out r: Int):
    r = 0
    var i = 0
    while True:
        if i >= n:
            break
        r += i
        i += 1
    return


def main():
    print(mk(4))
