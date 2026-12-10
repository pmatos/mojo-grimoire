@fieldwise_init
struct Int(Movable):
    var b: Bool
def main():
    var l = List[Int]()
    l.append(Int(True))
    print(l[0].b)
