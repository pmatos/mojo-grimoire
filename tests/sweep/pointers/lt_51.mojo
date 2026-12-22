def rpi(p: Pointer[Int, _]):
    print("rpi", p[])


def main():
    var a: List[Int] = [1]
    var p = Pointer(to=a[0])
    a.append(3)
    rpi(p)
