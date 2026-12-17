def main():
    var r = range(2)
    r.curr = 1
    var s = String(8)
    try:
        s += String(next(r))
        s += String(next(r))
    except e:
        print(s, r.curr)
        print(e)
    print(s)
