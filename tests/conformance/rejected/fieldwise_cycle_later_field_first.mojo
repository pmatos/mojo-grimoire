@fieldwise_init
struct P(Movable):
    var h: Array[P, 2]
    var q: Array[Q, 2]

@fieldwise_init
struct Q(Movable):
    var x: Int
    var x: Int

def main():
    print(1)
