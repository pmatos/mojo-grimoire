@fieldwise_init
struct R(Movable):
    var id: Int

def main():
    var a: R
    var b = a.copy()
    print(b.id)
