def main():
    var r = range(3)
    for i in r:
        try:
            if i == 0:
                continue
            if i == 1:
                raise "item"
            break
        except e:
            print(e)
        finally:
            print(i)
    print(r.curr, List[Int](r))
