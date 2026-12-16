def main() raises:
    var r = range(1)
    print(next(r))
    try:
        print(r.__next__())
    except err:
        print("rethrow", err)
        raise
    finally:
        print("position", r.curr)
