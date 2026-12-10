@fieldwise_init
struct Int(Movable):
    var b: Bool
def main():
    var a: Array[Int, 2] = [Int(True), Int(False)]
    print(a[0].b)
