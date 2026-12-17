def main():
    var c = flag()
    var t = Two(Res(1), Res(2))
    var u = t^
    print(u.a.id)
    t.a = Res(3)
    t.b = Res(4)
    var x = t.a^
    var y = t.b^
    print(x.id, y.id)
    if c:
        t = Two(Res(5), Res(6))
    print("end")
