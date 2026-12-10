@fieldwise_init
struct R(Movable):
    var id: Int

@fieldwise_init
struct H(Movable):
    var r: R

def main():
    var h = H(R(1))
    var c = h.r.copy()
    print(c.id)
