def f(mut a: Array[Int, 3], mut i: Int):
    print(a.unsafe_get(i))
def main():
    var a = [0, 5, 0]
    var i = 1
    f(a, i)
