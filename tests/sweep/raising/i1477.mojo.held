@fieldwise_init
struct Tag(Movable):
    var n: Int


def main():
    var t = Tag(7)
    for i in range(3):
        print(t.n)
        try:
            if i == 0:
                continue
            if i == 1:
                raise "x"
            break
        except e:
            print(e)
    print("end")
