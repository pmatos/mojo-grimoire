@fieldwise_init
struct R(Movable):
    var id: Int

def main():
    var xs = List[List[R]]()
    var c = xs[0].copy()
    print(len(c))
