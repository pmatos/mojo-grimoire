@fieldwise_init
struct Pair(Movable):
    var x: Int
    var y: Int


def main():                  # Pair has the fields x: Int and y: Int
    var i = 0
    while i < 2:
        i += 1
        var p: Pair
        p.x = 1
        p.y = 2
        print(p.x, p.y)
    print(i)
