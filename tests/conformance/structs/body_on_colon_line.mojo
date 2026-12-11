struct E: pass


struct F: pass;


@fieldwise_init
struct P(Copyable): var x: Int; var y: Int;


@fieldwise_init
struct Q(Copyable): var a: Int


@fieldwise_init
struct R(Copyable): pass
    ; var b: Int


def main():
    var p = P(1, 2)
    print(p.x + p.y)
    var q = Q(4)
    print(q.a)
    var r = R(5)
    print(r.b)
