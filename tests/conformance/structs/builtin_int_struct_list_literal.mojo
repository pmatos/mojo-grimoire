@fieldwise_init
struct Int(Movable):
    var b: Bool
def main():
    var l = [Int(True), Int(False)]
    print(l[0].b)
